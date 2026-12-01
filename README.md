# cluster-factorization

一般の二つのコンパクト化付き seed の間で、指定された admissible な境界格子等長写像を有限操作列へ構成的に分解する Lean 4 パッケージです。主目標は修正版ロードマップ §8.3 の全射性です。入力と出力の契約は [SPEC.md](SPEC.md)、作業順は [ロードマップ](roadmap/ClusterFactorization/README.md) にあります。

## ビルド

```sh
lake exe cache get
lake build --iofail
lake exe module-system
lake exe axioms
find ClusterFactorization -name '*.lean' -print |
  sed -e 's/\.lean$//' -e 's|/|.|g' |
  xargs lake exe check-imports ClusterFactorization scripts.DependencySmoke
```

Mathlib のリビジョンは TauCeti の依存関係を通じて固定しています。`scripts.DependencySmoke` は着手時に確認する供給 API の import を集めたモジュールです。上のコマンドはライブラリ内の全モジュールと供給 API の import 閉包を検査します。主題ごとの配置と依存方向は [SPEC.md](SPEC.md) にあります。

`RawPresentation.validate` は、正則完備扇の有限表示、階数二の電荷、指定縮約列を検証し、任意階数の境界格子の標準座標を返します。`RawInput.validateStructure` は、両端点の座標、境界の符号とシフト、指定された等長行列を有限検査します。一般の射の admissibility は、有限標識と双対整数錐から定めた正錐成分と正の数値的例外類の保存を証明して与える条件です。`ClusterFactorization.factorize input admissible` は操作列と、独立再実行が指定入力そのものを返す証明を計算します。

射線ベクトルで指定縮約を受け取る場合は `RawPresentation.validateContractionShape rays labels order origin` で `PresentationShape` を構成し、`shape.validate` で格子を検査します。`validateContractionShape_serializes` と `validateContractionShape_ofPresentation` で、射線・ラベル・縮約順・起点を双方向に照合できます。自由生成元上の写像から始める場合は `StructuralInput.validateGeneratorPullback` が指定格子への制限を検査し、元の全作用と境界標識を回収します。再実行は `replayStructural` を呼び、返された `StructuralInput` の `generatorPullback` と `marking` から自由生成元上の全作用と境界の符号・シフトを読み取ります。

## チャレンジと計算例

[出題](challenges/boundary-factorization/BoundaryFactorization.lean)は、任意の admissible な符号付き境界格子等長写像に対し、独立再生が終点・境界標識・整数格子作用を回収する操作列の存在を問います。[解答](challenges/boundary-factorization/Solution/BoundaryFactorization.lean)は出題の座標をライブラリの標準座標に移し、`ClusterFactorization.factorize` の語が出題側の再生規則でも同じ作用を持つことを示します。

Linux で `bwrap` (bubblewrap) を利用できる環境から、リポジトリのルートで次を実行します。

```sh
./challenges/boundary-factorization/verify.sh
```

スクリプトは出題と解答を別々に同じモジュール名でコンパイルし、一時ディレクトリにエクスポートします。Lean Comparator が定理文と依存する定義の一致、許可公理、カーネル検証を確認し、結果を JSON で出力します。[Comparator の設定](challenges/boundary-factorization/comparator.json)を参照してください。

VS Code でこのリポジトリを開き、[計算例](Demo/BoundaryFactorization.lean)の `#html` 行にカーソルを置くと、Lean InfoView に扇の図、分解語、引き戻し行列が表示されます。

## PR のレビュー

各 PR に対応する仕様の節、公開する定理または API、供給 API、再現コマンドを添えます。レビューでは正しさ、再利用、差分の範囲、配置を確認します。特に、汎用の証明義務は具体例の成功とは別に確認し、現在の差分から導ける結論の範囲を記録します。実際に使った供給 API と比較結果は [REUSE.md](ClusterFactorization/REUSE.md) に追記します。

## 自動運用の設計

`cluster-factorization` を独立した Git リポジトリと Lake パッケージとして運用します。[SPEC.md](SPEC.md) に定理の仮定・結論と受入基準を定義します。[作業一覧](roadmap/ClusterFactorization/README.md) は、その仕様を参照する作業 ID と着手順を管理します。

### QPainleve と共通の運用

既存の TauCetiWorker、TauCetiReview、TauCetiTools と実行ホストを使います。`tauceti.toml` の `repositories.content` と `repositories.roadmap` には同じ `cluster-factorization` リポジトリを指定します。`lean.roots` は `ClusterFactorization`、`roadmap.active_dir` は `roadmap` とし、Worker は `ClusterFactorization` 領域とその作業一覧を指定して起動します。レビューでは QPainleve と同じ正しさ、再利用、差分の範囲、配置の四観点を使います。

定理や受入条件を改訂するときは、仕様と該当する作業項目を同じ PR で確認します。標準の `scope` が仕様・作業一覧・CI 設定を自動マージ対象の外に置きます。通常の実装 PR で更新する再利用記録は `ClusterFactorization/` 以下に置きます。

### 実行と完了

初期導入は固定版の `tauceti-tools doctor --no-extras` で確認します。`.github/` は同じ版の TauCetiTools が生成するファイルを使います。標準 CI は `lake build` でライブラリの定義と証明をビルドします。最初の証明 PR で、Worker の着手、標準 CI、独立レビュー、マージ、次の項目の着手を確認します。

通常運用では、作者が CI やレビュー指摘を修正し、同じ head の CI と四項目の判定が揃うと既存の `auto-merge` がキューに入れます。Worker は対象ブランチのマージ記録と各項目の `needs` から次の仕事を選びます。仕様の変更が必要な問題は、欠けている補題または反例を記録して仕様改訂として扱います。

実装の完了は、一般の入力に対する `factorize` の正当性、独立再実行との一致、import 閉包と公理依存で判定します。
