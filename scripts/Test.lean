module

import ClusterFactorization.Tests.Factorization
meta import ClusterFactorization.Tests.Factorization

#eval (do
  match ClusterFactorization.Tests.checkInputs with
  | .ok () => pure ()
  | .error name => throw (IO.userError name) : IO Unit)
