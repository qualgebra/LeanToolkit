/- Composing, in another module, functions over the sum of `Test.CrossFile.Sum`. -/
module

public import Test.CrossFile.Sum

@[expose] public section

namespace test.crossFile

fnsum Expr.eval : Expr → Nat := Arith.eval |+ Cond.eval

example : Expr.eval (.ite (.num 0) (.num 1) (.add (.num 2) (.num 3))) = 5 := by decide
example : Expr.eval (.ite (.num 7) (.num 1) (.num 2)) = 1 := by decide

-- the coercions generated in the other module are available here too
example : Expr := (Arith.num 3 : Arith)

end test.crossFile
