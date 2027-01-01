import Terminal

/-!
# Twelve vertical letters

The external queries use (i) a residue-class obstruction for centered
windows, (ii) a complementary pair of windows and (iii) parity on the
double cover. We prove all three for arbitrary allowed widths.
-/

namespace BinaryCircle
open Finset
namespace Circle

variable {r s : ℤ} (w : Circle r s)

def shade (i : ℤ) : ℤ := (w.X i-i)%2

lemma shade_bounds (i : ℤ) : w.shade i = 0 ∨ w.shade i = 1 := by
  unfold shade
  omega

theorem shade_flip (i t : ℤ) (odd : (r+s)%2 = 1) (ht : t%2 = 1) :
    w.shade (i+t*s) ≠ w.shade i := by
  have step : (t*(r-s))%2 = 1 := by
    rw [Int.mul_emod,ht,one_mul]
    omega
  rw [mul_sub] at step
  unfold shade
  rw [w.periodic_mul]
  omega

theorem shade_equal (i k : ℤ) (hk : 0 ≤ k) (bk : 2*(k+1) ≤ s)
    (none : w.repeatCount (k+1) = 0) (h : ¬ w.offCenter i k) :
    w.shade (i+2*k+1) = w.shade i := by
  have ne : (w.X (i+2*k+1)-w.X i)%2 ≠ 0 :=
    fun e => h (w.zero_forces_off i k hk bk none e)
  unfold shade
  omega

theorem orbit_obstruction (i k t : ℤ) (n : ℕ) (odd : (r+s)%2 = 1)
    (hk : 0 ≤ k) (bk : 2*(k+1) ≤ s) (none : w.repeatCount (k+1) = 0)
    (ht : t%2 = 1) (len : (n : ℤ)*(2*k+1) = t*s) :
    ∃ j : ℕ, j < n ∧ w.offCenter (i+j*(2*k+1)) k := by
  by_contra fail
  have color (j : ℕ) (hj : j ≤ n) :
      w.shade (i+j*(2*k+1)) = w.shade i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := w.shade_equal (i+j*(2*k+1)) k hk bk none
        (fun e => fail ⟨j,hj,e⟩)
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,
          show i+(j : ℤ)*(2*k+1)+(2*k+1) = i+(j : ℤ)*(2*k+1)+2*k+1 by omega,step]
      exact ih (by omega)
  exact w.shade_flip i t odd ht (by rw [← len]; exact color n le_rfl)

theorem complementary_obstruction (i k l : ℤ) (odd : (r+s)%2 = 1)
    (hk : 0 ≤ k) (bk : 2*(k+1) ≤ s) (a : w.repeatCount (k+1) = 0)
    (hl : 0 ≤ l) (bl : 2*(l+1) ≤ s) (b : w.repeatCount (l+1) = 0)
    (total : 2*k+1+(2*l+1) = s) :
    w.offCenter i k ∨ w.offCenter (i+2*k+1) l := by
  by_contra! bad
  have first := w.shade_equal i k hk bk a bad.1
  have last := w.shade_equal (i+2*k+1) l hl bl b bad.2
  apply w.shade_flip i 1 odd (by omega)
  rw [show i+1*s=i+2*k+1+2*l+1 by omega,last,first]


/-- The final row is covered by the general terminal-row theorem.
Seven external decisions supply the hypotheses concerning rows 2 to 5. -/
theorem twelve_endpoint (hs : s = 12) (odd : (r+s)%2 = 1)
    (b : 1 ≤ w.repeatCount 2)
    (cd : 1 ≤ w.repeatCount 3 + w.repeatCount 4)
    (ce : 1 ≤ w.repeatCount 3 + w.repeatCount 5)
    (de : 1 ≤ w.repeatCount 4 + w.repeatCount 5)
    (tight : w.repeatCount 1 ≤ 1 → w.repeatCount 2 ≤ 1 →
      1 ≤ w.repeatCount 3 ∧ 1 ≤ w.repeatCount 4 ∧ 1 ≤ w.repeatCount 5) :
    (r+s-1)/2 ≤ w.N := by
  have a := w.first_positive (by omega) odd
  have c := w.repeat_nonneg 3
  have d := w.repeat_nonneg 4
  have e := w.repeat_nonneg 5
  have f := w.terminal_positive 6 (by omega) (by omega)
  have t₁ := w.count_step 1
  have t₂ := w.count_step 2
  have t₃ := w.count_step 3
  have t₄ := w.count_step 4
  have t₅ := w.count_step 5
  have t₆ := w.count_step 6
  norm_num only [Int.reduceSub] at t₁ t₂ t₃ t₄ t₅ t₆
  rw [w.repeats_identity,show s/2=6 by omega]
  by_cases low : w.repeatCount 1 ≤ 1 ∧ w.repeatCount 2 ≤ 1
  · have := tight low.1 low.2
    omega
  · omega

#print axioms shade_bounds
#print axioms shade_flip
#print axioms shade_equal
#print axioms orbit_obstruction
#print axioms complementary_obstruction
#print axioms twelve_endpoint

end Circle
end BinaryCircle
