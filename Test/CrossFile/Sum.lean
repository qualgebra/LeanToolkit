/-
  A type sum declared in one module and composed over in another
  (`Test.CrossFile.Fn`).  Functions that other modules compose with `fn` must be
  exposed (`@[expose]`), so that their unfolding equations are available there.
-/
module

public import LeanToolkit

@[expose] public section

namespace test.crossFile

inductive Arith
  | num (n : Nat)
  | add (a b : Arith)

def Arith.eval : Arith → Nat
  | .num n => n
  | .add a b => eval a + eval b

inductive Cond
  | ite (c t e : Cond)

def Cond.eval : Cond → Nat
  | .ite c t e => if eval c = 0 then eval e else eval t

inductive Expr := Arith |+ Cond

end test.crossFile
