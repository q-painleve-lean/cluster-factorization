# 再利用台帳

供給 API は TauCeti `3997526cddaa3108eb0ff76655db94f82aeb96cc` と Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` で確認する。

| 利用先 | 供給元と比較 |
| --- | --- |
| `ClusterFactorization.Fan.validate`、`Fan.ker_reduce` | 二本の ray を列とする `Matrix.det` を実行時にも使い、証明では `Mathlib.LinearAlgebra.Matrix.Determinant.Basic` の `Matrix.det_fin_two_of` で積差に展開する。原始性は `Int.gcd`、巡回添字は `finRotate` を使う。 |
| `ClusterFactorization.Fan.isRegular_adjacentCone`、`Fan.adjacentCone_inf_succ_isFaceOf` | `TauCeti.LinearAlgebra.Matrix.ToLinearEquiv` の `Matrix.toLinearEquiv_basisFun_apply` で行列式 1 の隣接列を整数基底に移す。`TauCeti.Geometry.Toric.Algebraic.Ray.Face` の `TauCeti.Toric.isRegularCone_hull_image_basis` で正則性を得る。隣接錐の共有射線は `TauCeti.Geometry.Convex.Cone.Face.Simplicial` の `PointedCone.isFaceOf_hull_image` で両側の面に接続する。 |
| `ClusterFactorization.Fan.exists_strictMono_direction` | `Finset.card_eq_one_iff_existsUnique` で回転の切れ目を特定し、`finCycle` で始点を移す。半平面と傾きに既存の `Prod.Lex` の順序を使い、隣接比較を `Fin.strictMono_iff_lt_succ` で列全体に延ばす。 |
| `ClusterFactorization.Fan.toToricFan`、`Fan.primitive_rays_toToricFan` | `TauCeti.Geometry.Toric.Algebraic.Fan.Basic` の `Fan.ofCones` と `Fan.isComplete_iff` に、同じ Mathlib 固定版の `Mathlib.Order.Circular` の `Set.cIcc` を使って方向区間の被覆と共通面を証明し、それを渡す。`Fan.isRegular_ofCones_iff` で隣接錐の正則性を移す。`Ray.Face` の `toricRayEquivOfLinearIndependent` で各錐の射線を隣接基底と照合し、`Module.Basis.isPrimitive` と `IsPrimitiveGenerator.unique` で原始生成元を同定する。 |
| `ClusterFactorization.Fan.starSubdivide`、`Fan.unstarSubdivide_starSubdivide` | `Fin.insertNth` と `Fin.succAbove` で射線位置を保ち、`Fin.sum_univ_succAbove` で挿入前後の一周検査を比較する。新列の原始性と相異性は、隣接行列式と方向順序から導く。逆操作は `Array.getElem_eraseIdx` と既存の `Fan.validate_complete` を使って元の扇に戻ることを示す。 |
| `ClusterFactorization.Fan.toToricFan_starSubdivide`、`Fan.starSubdivide_isSubdivision` | TauCeti の `Fan.mem_starSubdivisionAlong_cones` と `Fan.mem_starSubdivision_cones` で置換後の二錐を同定する。逆向きの包含には `IsToricCone.le_of_isFaceOf_of_sum_primitiveGenerator_mem` と挿入後の完備性を使う。細分関係は `Fan.starSubdivisionAlong_isSubdivision` から得る。 |
| `ClusterFactorization.Fan.starCoordinatesEquiv`、`Fan.starCoordinatesEquiv_pairing` | `Fin.insertNth` で端点の係数和と例外係数を挿入し、既存の `Fan.ker_reduce` と `Fan.reduce_expand` で文字関係を除く。自由生成元での pairing は `LinearMap.BilinForm.ext_basis`、`Module.Basis.prod`、`Matrix.toBilin'_single` で行列の成分計算に帰着し、`Fan.fullGram_toBilin'_reduce` で補助格子に移す。 |
| `ClusterFactorization.Boundary.Cycle.subdivide`、`Boundary.History.validate` | `Mathlib.Data.List.Perm.Basic` の `List.perm_insertIdx` と `List.Perm.nodup_iff` で既存 ID の相異性を保存する。`List.insertIdx` は尾から一つ進んだ位置へ挿入し、`finRotate` で頭を求める。 |
| `ClusterFactorization.PresentationShape.starSubdivide` | 既存の `Boundary.History.insert` と `Fan.starSubdivide` を同じ辺に適用する。境界側と射線側の添字を `Fin.succAbove` で輸送し、`finCycle` の剰余表示から挿入後の対応を証明する。 |
| `ClusterFactorization.Fan.quotientEquiv` | `Mathlib.LinearAlgebra.Isomorphisms` の `LinearMap.quotKerEquivOfSurjective` を使う。`Fan.reduce` の核が二つの座標文字の像であることを示し、最初の二本を消去した座標と一致させる。 |
| `ClusterFactorization.Fan.gramMatrix_integralBasis`、`Fan.quotientIntegralEquiv_preserves_pairing` | `TauCeti.LinearAlgebra.IntegralLattice.Gram` の `TauCeti.IntegralLattice.gramMatrix_ofGramMatrix` と `TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates` の `TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv`、`form_ofGramMatrix_basisFun_intCast` を使う。`Fan.fullGram` の壁と交点の式はチャレンジ原稿の整数格子表示に従う。主因子関係を消すことと、基底の消去で交点形式が一致することを証明する。 |
| `ClusterFactorization.Lattice.kernelCoordinates` | `Mathlib.Data.Int.GCD` の `Int.gcdA`、`Int.gcdB`、`Int.gcd_eq_gcd_ab` で隣り合う二列を縮約し、可逆な整数座標変換を構成する。立場の異なる整数行を別の型に再定義せず、`Mathlib.LinearAlgebra.Matrix.ToLin` の `dotProductBilin` の核に対する `LinearEquiv` を返す。 |

## 後続の比較候補

| 責務 | 供給候補 | 最初の比較 |
| --- | --- | --- |
| 縮約後の座標 | `TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Splitting` の `TauCeti.IntegralLattice.isCompl_span_singleton_orthogonal_of_isUnit` | 単位ノルム元による直交分解を、`kernelCoordinates` で計算する縮約の座標と比較する。 |
| 格子等長写像 | `TauCeti.LinearAlgebra.IntegralLattice.Isometry.Matrix` の `TauCeti.IntegralLattice.Isometry.toIsometryMatrices` | 異なる始域・終域の場合の型と、整数行列の検証との比較 |
| 変異の基底変換 | `TauCeti.Algebra.Cluster.ExchangeMatrix.Factorization` の `TauCeti.matrixMutation_eq_mul` | 電荷の行列式、TauCeti の符号規約、引き戻しの合成順 |
| 独立 X 変数上の語 | `TauCeti.Algebra.Cluster.YSeed.Word`、`TauCeti.Algebra.Cluster.CoefficientSemifield.Universal` の `TauCeti.QsfZero.toFractionRing_injective` | 操作列から得られる `Qsf` 上の置換と符号付き格子作用の比較 |

`scripts/DependencySmoke.lean` は供給候補をまとめたビルド・import 検査用のモジュールです。各 API を実際に使った宣言とその比較証明は、上の表に記録していきます。
