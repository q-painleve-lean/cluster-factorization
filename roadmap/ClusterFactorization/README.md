# ClusterFactorization
<!-- tauceti-targets:v1 -->

主目標は、一般の二対象間の admissible な境界格子等長写像の構成的分解です。修正版ロードマップ §8.3 に従い、任意階数の入力について、独立再実行で指定された終端、全行列、向きと移動量を回収します。

admissibility は有限標識と双対整数錐から定まる正錐成分・正例外類の保存です。変異の保存はファイバー交点、同期延長は直交分解に基づきます。

## ClusterFactorization

- [ ] `winding-order` — 一周する巡回方向列と区間性（1.1） (needs: none)
- [ ] `complete-regular-fan` — 有限射線列と正則完備扇の比較（1.1） (needs: `winding-order`)
- [ ] `star-subdivision` — 星細分・逆細分、全変換と直交分裂（1.2–1.3） (needs: `complete-regular-fan`)
- [ ] `common-refinement` — 有限星細分による共通扇と履歴の回収（1.2） (needs: `star-subdivision`)
- [ ] `auxiliary-lattice-invariants` — 単模性、符号数、特性元、K²+rank（1.3） (needs: `common-refinement`)
- [ ] `integer-kernel-basis` — 全射整数線形形式の核基底と整数逆変換（1.4） (needs: none)
- [ ] `minimal-coordinates` — 一般の指定縮約、重み、Q、境界独立性、電荷核・商（2.1–2.6） (needs: `auxiliary-lattice-invariants`, `integer-kernel-basis`)
- [ ] `validate-input` — 合法な一般対象・電荷階数二・指定整数行列の有限構造検証（1.1、2.2、3.4） (needs: `minimal-coordinates`)
- [ ] `mutation-action` — 全生成元上の作用、逆変異、交換行列、星細分自然性（3.1–3.3） (needs: `minimal-coordinates`, `star-subdivision`)
- [ ] `move-replay` — 基本操作列の意味論と合成、境界向きの記録（3.4） (needs: `mutation-action`, `validate-input`)
- [ ] `synchronize-boundaries` — 二分木の合併と残余写像の直交拡張（2.4） (needs: `common-refinement`, `move-replay`)
- [ ] `general-positive-side` — 双対整数錐、縮約・星細分の半群比較、有限ジェットからの符号判定（4.1–4.6） (needs: `minimal-coordinates`, `auxiliary-lattice-invariants`)
- [ ] `admissible-stabilization` — ファイバー交点による変異の保存、節点拡張の三分岐による同期延長（4.7–4.8） (needs: `general-positive-side`, `mutation-action`, `synchronize-boundaries`)
- [ ] `descent-markings` — 基準扇、全変換基底、構造的状態、incidence の等式（3.4、4.11、5.1） (needs: `synchronize-boundaries`)
- [ ] `multiplicity-positivity` — 全中心多重度の非負性、正次数、近接不等式（4.9–4.11） (needs: `descent-markings`, `admissible-stabilization`)
- [ ] `elementary-pivots` — 内部・角 pivot、平面遷移、ruling 交換と全不変条件（5.1–5.7） (needs: `descent-markings`, `multiplicity-positivity`)
- [ ] `basic-degree-blocks` — 平面、高多重度切断、低多重度の各分岐（6.1–6.3） (needs: `multiplicity-positivity`, `elementary-pivots`)
- [ ] `tracked-high-fibers` — 中心集合の削除、追跡先の変更、閾値不等式、二つの出口（7.1–7.6） (needs: `multiplicity-positivity`, `elementary-pivots`)
- [ ] `descent-endpoint` — 例外の置換、枠回収、指定残余写像と標的逆細分（8.2–8.3） (needs: `descent-markings`)
- [ ] `total-factorization` — 全分岐の整礎再帰、具体語と指定行列の回収（8.1–8.3） (needs: `basic-degree-blocks`, `tracked-high-fibers`, `descent-endpoint`)
- [ ] `final-verification` — 独立再実行、全格子作用、依存閉包、公理依存、単体チャレンジのビルド (needs: `total-factorization`)

## 受入条件

- 任意の合法な一般対象と admissible な指定写像から、有限整数演算で操作列を構成する。
- 独立再実行で、標的の扇・ラベル・指定縮約と起点、全格子行列、向き、移動量を照合する。
- すべての分岐で完全な次状態を構成し、各非終端ブロックで辞書式降下を証明する。
- Mathlib と Tau Ceti に基づく主部のビルド、公理依存、import 閉包を確認する。
