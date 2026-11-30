# ClusterFactorization
<!-- tauceti-targets:v1 -->

目標は [SPEC.md](../../SPEC.md) §1–11 の計算可能な全域分解器と §12 の元のチャレンジ定理を、代数曲面を使わずに証明することです。
以下の slug は作業 ID です。PR 本文に対応する仕様の節と証明した定理を示します。
現行の入力検査、補助格子、隣接錐の実装は、独立レビュー後に content の既定ブランチに入る初期状態とする。
項目の一部を実装した PR は `partial` マーカーを使う。証明の仮定・結論は仕様を保つ。

## ClusterFactorization

- [ ] `winding-order` — §1.1 の一周検査から、二周を排除した巡回順と連続区間の性質を導く (needs: none)
- [ ] `complete-regular-fan` — §1.1 の射線列から、射線が一致し、任意の二錐が共通面で交わり、平面を覆う正則 TauCeti 扇を構成する (needs: `winding-order`)
- [ ] `star-subdivision` — §2.2 の星細分と逆細分を計算し、TauCeti の星細分、補助格子の直交直和、引き戻しを照合する (needs: `complete-regular-fan`)
- [ ] `common-refinement` — §3.2 の滑らかな共通細分と両側の星細分列を、停止性付きで計算する (needs: `star-subdivision`)
- [ ] `auxiliary-lattice-invariants` — §1.2 のユニモジュラー性、符号数、標準類の特性と平方の式を平面扇との比較から導く (needs: `common-refinement`)
- [ ] `integer-kernel-basis` — §1.4 の整数線形形式の核に対する決定的な基底変換と整数逆変換を拡張 Euclid 法で構成する (needs: none)
- [ ] `minimal-coordinates` — §1.3–1.4 の節点縮約、重み付き境界、直交分解と座標 API を証明し、自己ループと二辺を実行例で検証する (needs: `auxiliary-lattice-invariants`, `integer-kernel-basis`)
- [ ] `validate-input` — §1.5 と §9.1 の入力検証器の健全性・完全性を示し、指定された行列と向き、ずらしを読む (needs: `minimal-coordinates`)
- [ ] `mutation-action` — §2.3 の変異を整数データで実装し、交換行列変異、最小格子の作用、逆変異と枠同定を証明する (needs: `minimal-coordinates`, `star-subdivision`)
- [ ] `move-replay` — §2 全体の `Move` と `replay` を完成し、最小格子行列・境界対応・終端表示の合成を証明する (needs: `mutation-action`, `validate-input`)
- [ ] `synchronize-boundaries` — §3 の同期細分と指定された残余写像の延長を構成し、初期の引き戻しを保存する (needs: `common-refinement`, `move-replay`)
- [ ] `descent-markings` — §3.3–4 の基準扇、直線類・ファイバー類、全変換例外類、中心の incidence と次数の等式を構成する (needs: `synchronize-boundaries`)
- [ ] `multiplicity-positivity` — §5.1–5.4 の有限ジェットによる非負性、正の次数、近接不等式を証明する (needs: `descent-markings`)
- [ ] `elementary-pivots` — §6 の各操作を実装し、新旧の基準扇、全変換例外類、残余写像の対応と次数の更新を証明する (needs: `descent-markings`, `multiplicity-positivity`)
- [ ] `basic-degree-blocks` — §7.1–7.4 の全分岐で有効な次状態と辞書式減少を構成する (needs: `multiplicity-positivity`, `elementary-pivots`)
- [ ] `tracked-high-fibers` — §7.5 の全 subcase で追跡中心の輸送、出口の合法性、数値的不等式を証明する (needs: `multiplicity-positivity`, `elementary-pivots`)
- [ ] `descent-endpoint` — §8 の終端同定、標的側の逆細分、指定行列の回収を証明する (needs: `descent-markings`)
- [ ] `total-factorization` — §7.6 と §9 の全分岐を整礎再帰でつなぎ、`factorize` と `factorizeRaw` の全域性・正当性を証明し、平面の反射を replay する (needs: `basic-degree-blocks`, `tracked-high-fibers`, `descent-endpoint`)
- [ ] `challenge-input-bridge` — §12.1–12.2 の元のチャレンジの縮約列・格子を有効入力に移し、境界と符号の規約が一致することを示す (needs: `validate-input`)
- [ ] `signed-word-action` — §12.3 の任意の符号付きループについて選択に依存しない格子作用を構成し、合成と有限指数の場合を扱う (needs: `challenge-input-bridge`, `move-replay`)
- [ ] `qsf-action-comparison` — §12.3 の独立 X 変数上での `Qsf` 作用の等号と符号付き格子作用の等号の両方向を証明する (needs: `signed-word-action`)
- [ ] `challenge-iso` — `factorize` による全射性を使い、§12.1 と同じ仮定・結論の定理と二例への適用を完成する (needs: `total-factorization`, `qsf-action-comparison`)
- [ ] `final-verification` — §11.1–11.3 の実行例と全分岐、独立 replay、全自作モジュールの import 閉包、主要定理の公理検査を一つの再現可能な受入検証に揃える (needs: `challenge-iso`)
