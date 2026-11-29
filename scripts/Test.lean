module

import ClusterFactorization.Tests.Input
meta import ClusterFactorization.Tests.Input

#eval (do
  match ClusterFactorization.Tests.checkInputs with
  | .ok () => pure ()
  | .error name => throw (IO.userError name) : IO Unit)
