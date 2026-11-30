import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
Periodic sequences represented by integer-valued rational polynomials.
Source: Victor Wang, MathOverflow question 102257, https://mathoverflow.net/q/102257.
The update settles the greatest order. The other questions ask for a count and
a description at each exact order. The count below uses integer determinantal
divisors, which depend only on the period and the order. The description uses
the coefficients in the binomial polynomial basis. Credit: @westpjotr83.
-/

namespace OMA.S_mo_102257

abbrev Word (n m : ℕ) := ZMod n → ZMod m

/-- The forward cyclic difference. A residue class of 0 indexes the last entry
in the source's convention of numbering the entries from 1 to n. -/
def difference {n m : ℕ} (a : Word n m) : Word n m :=
  fun x => a (x + 1) - a x

/-- The least number of differences needed to give the zero word. -/
def ExactOrder {n m : ℕ} (a : Word n m) : ℕ → Prop
  | 0 => a = 0
  | r + 1 => difference^[r + 1] a = 0 ∧ difference^[r] a ≠ 0

/-- The Newton basis coefficient equations for period n, using r coefficients.
Vandermonde's identity expands binom(x+n,k) - binom(x,k) in this basis. -/
def periodMatrix (n r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  fun row col => if row < col then (n.choose (col.val - row.val) : ℤ) else 0

/-- Absolute gcd of the determinants of the t-rowed minors. Including
repeated and reordered indices changes neither the gcd nor its zero case. -/
noncomputable def minorGcd (n r t : ℕ) : ℕ := by
  classical
  exact (Finset.univ : Finset ((Fin t → Fin r) × (Fin t → Fin r))).gcd
    (fun ij => ((periodMatrix n r).submatrix ij.1 ij.2).det.natAbs)

/-- Consecutive determinantal divisors yield the Smith invariant factors.
The final zero factor counts one free residue. The empty product is 1. -/
noncomputable def cumulativeCount (n m r : ℕ) : ℕ :=
  ∏ t ∈ Finset.range r, Nat.gcd m (minorGcd n r (t + 1) / minorGcd n r t)

/-- The count at exact order is the difference of two nested kernel sizes. -/
noncomputable def orderCount (n m : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => cumulativeCount n m (r + 1) - cumulativeCount n m r

/-- Newton coefficients give the word on nonnegative integer representatives.
The matrix equations ensure periodicity, and a nonzero last coefficient
gives exact order. For r = 0 the coefficient tuple is empty. -/
def NewtonDescription {n m : ℕ} (a : Word n m) (r : ℕ) : Prop :=
  ∃ c : Fin r → ZMod m,
    (∀ x : ℕ, a (x : ZMod n) = ∑ k : Fin r, (x.choose k.val : ZMod m) * c k) ∧
    (∀ l : Fin r, (∑ k : Fin r, ((periodMatrix n r l k : ℤ) : ZMod m) * c k) = 0) ∧
    (∀ k : Fin r, k.val + 1 = r → c k ≠ 0)

/-- The sharp maximum, the number of labelled words of each order, and a
Newton-coefficient characterization. A word can have a period dividing n. -/
theorem main :
    ∀ p i j : ℕ, p.Prime → 0 < i → 0 < j →
      let n := p ^ i
      let m := p ^ j
      let M := n + (j - 1) * n.totient
      IsGreatest {r : ℕ | ∃ a : Word n m, ExactOrder a r} M ∧
        ∀ r : ℕ, r ≤ M →
          Nat.card {a : Word n m // ExactOrder a r} = orderCount n m r ∧
          ∀ a : Word n m, ExactOrder a r ↔ NewtonDescription a r := by
  sorry

end OMA.S_mo_102257
