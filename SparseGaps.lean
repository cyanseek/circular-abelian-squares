import OddDilation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# An endpoint theorem for arbitrary large gaps

The number of vertical letters is s. There are at least 3*s horizontal
letters between any consecutive vertical letters. This is an assumption
on the minimum alone, with no upper bound or common divisor.
-/

namespace BinaryCircle
open Finset
namespace Circle

variable {r s : ℤ} (w : Circle r s)


/-! ## Extremes of sums of odd numbers of consecutive gaps -/

def span (i n : ℤ) : ℤ := w.X (i+n) - w.X i

lemma span_bounds {m M : ℤ} (hm : ∀ i, m ≤ w.gap i) (hM : ∀ i, w.gap i ≤ M)
    (i n : ℤ) (hn : 0 ≤ n) : n*m ≤ w.span i n ∧ w.span i n ≤ n*M := by
  have h (l : ℕ) : (l : ℤ)*m ≤ w.span i l ∧ w.span i l ≤ (l : ℤ)*M := by
    induction l with
    | zero => simp [span]
    | succ l ih =>
      have h₁ := hm (i+l+1)
      have h₂ := hM (i+l+1)
      unfold gap at h₁ h₂
      rw [add_sub_cancel_right] at h₁ h₂
      unfold span at *
      rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,← add_assoc]
      omega
  simpa only [Int.toNat_of_nonneg hn] using h n.toNat

def window (k : ℕ) (i : ℤ) : ℤ := w.span i (2*k+1)

lemma window_zero (i : ℤ) : w.window 0 i = w.gap (i+1) := by
  simp [window, span, gap]

lemma window_bounds (k : ℕ) (i : ℤ) :
    0 ≤ w.window k i ∧ w.window k i ≤ (2*k+1)*r := by
  have h := w.span_bounds (fun j => (w.gap_bounds j).1) (fun j => (w.gap_bounds j).2)
    i (2*k+1) (by omega)
  simpa only [mul_zero,window] using h

lemma window_least (k : ℕ) :
    ∃ i : ℤ, ∀ j : ℤ, w.window k i ≤ w.window k j := by
  obtain ⟨_,⟨i,rfl⟩,h⟩ :=
    Int.exists_least_of_bdd (P := fun x => ∃ i, w.window k i = x)
      ⟨0,fun _ ⟨i,he⟩ => he ▸ (w.window_bounds k i).1⟩ ⟨_,0,rfl⟩
  exact ⟨i,fun j => h _ ⟨j,rfl⟩⟩

lemma window_greatest (k : ℕ) :
    ∃ i : ℤ, ∀ j : ℤ, w.window k j ≤ w.window k i := by
  obtain ⟨_,⟨i,rfl⟩,h⟩ :=
    Int.exists_greatest_of_bdd (P := fun x => ∃ i, w.window k i = x)
      ⟨(2*k+1)*r,fun _ ⟨i,he⟩ => he ▸ (w.window_bounds k i).2⟩ ⟨_,0,rfl⟩
  exact ⟨i,fun j => h _ ⟨j,rfl⟩⟩

noncomputable def low (k : ℕ) : ℤ := w.window k (w.window_least k).choose
noncomputable def high (k : ℕ) : ℤ := w.window k (w.window_greatest k).choose
noncomputable def spread (k : ℕ) : ℤ := w.high k - w.low k

lemma low_le (k : ℕ) (i : ℤ) : w.low k ≤ w.window k i :=
  (w.window_least k).choose_spec i

lemma le_high (k : ℕ) (i : ℤ) : w.window k i ≤ w.high k :=
  (w.window_greatest k).choose_spec i

lemma spread_nonneg (k : ℕ) : 0 ≤ w.spread k :=
  sub_nonneg.mpr (w.low_le k _)

lemma gap_low (i : ℤ) : w.low 0 ≤ w.gap i := by
  simpa only [window_zero,sub_add_cancel] using w.low_le 0 (i-1)

lemma gap_high (i : ℤ) : w.gap i ≤ w.high 0 := by
  simpa only [window_zero,sub_add_cancel] using w.le_high 0 (i-1)

lemma span_minmax (i n : ℤ) (hn : 0 ≤ n) :
    n*w.low 0 ≤ w.X (i+n) - w.X i ∧ w.X (i+n) - w.X i ≤ n*w.high 0 :=
  w.span_bounds w.gap_low w.gap_high i n hn

lemma window_le_period (k : ℕ) (h : 2*(k : ℤ)+1 ≤ s) : w.high k ≤ r := by
  let i := (w.window_greatest k).choose
  change w.X (i+(2*k+1)) - w.X i ≤ r
  have hh := w.mono (show i+(2*k+1) ≤ i+s by omega)
  rw [w.periodic] at hh
  omega

/-- A constant odd-width window sum must be even in an odd-length circle. -/
lemma flat_even (k : ℕ) (hodd : (r+s)%2 = 1) (h : w.spread k = 0) :
    w.low k % 2 = 0 := by
  have hconst (i : ℤ) : w.X (i + (2*k+1)) = w.X i + w.low k := by
    have ha := w.low_le k i
    have hb := w.le_high k i
    unfold spread at h
    unfold window span at ha hb
    omega
  have repeat' (n : ℕ) : w.X ((n : ℤ)*(2*k+1)) = w.X 0 + (n : ℤ)*w.low k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,hconst,ih]
      omega
  have he := repeat' s.toNat
  have hs := w.hs
  rw [Int.toNat_of_nonneg hs.le, mul_comm s (2*(k : ℤ)+1)] at he
  have hp := w.periodic_mul 0 (2*k+1)
  rw [zero_add] at hp
  have heq : s*w.low k = (2*(k : ℤ)+1)*r := by omega
  have hm := congrArg (fun x : ℤ => x%2) heq
  change s*w.low k%2 = (2*(k : ℤ)+1)*r%2 at hm
  rw [Int.mul_emod,Int.mul_emod (2*(k : ℤ)+1) r,
    show (2*(k : ℤ)+1)%2 = 1 by omega,one_mul] at hm
  by_contra hbad
  rw [show w.low k%2 = 1 by omega,mul_one] at hm
  omega


/-! ## A range inequality independent of the gap sequence -/

lemma window_identity (i j : ℕ) (p : ℤ) :
    w.window i p + w.window j (p + (2*i+1)) - w.window (i+j) (p+1) =
      w.window 0 p := by
  unfold window span
  rw [show p+(2*(i : ℤ)+1)+(2*(j : ℤ)+1) = p+1+(2*((i+j : ℕ) : ℤ)+1) by omega]
  simp only [Nat.cast_zero,mul_zero,zero_add]
  omega

lemma spread_three (i j : ℕ) :
    w.spread 0 ≤ w.spread i + w.spread j + w.spread (i+j) := by
  let p := (w.window_greatest 0).choose
  let q := (w.window_least 0).choose
  have hhi : w.high 0 ≤ w.high i + w.high j - w.low (i+j) := by
    change w.window 0 p ≤ _
    rw [← w.window_identity i j]
    exact sub_le_sub (add_le_add (w.le_high _ _) (w.le_high _ _)) (w.low_le _ _)
  have hlo : w.low i + w.low j - w.high (i+j) ≤ w.low 0 := by
    change _ ≤ w.window 0 q
    rw [← w.window_identity i j]
    exact sub_le_sub (add_le_add (w.low_le _ _) (w.low_le _ _)) (w.le_high _ _)
  unfold spread
  omega

noncomputable def totalSpread (L : ℕ) : ℤ := ∑ i ∈ range L, w.spread i

lemma spread_recurrence (n : ℕ) :
    ((n : ℤ)+2)*w.spread 0 ≤ 2*w.totalSpread (n+2) + ((n : ℤ)-2)*w.spread (n+1) := by
  let f := fun i : ℕ => w.spread (i+1)
  have h : ∑ _i ∈ range n, w.spread 0 ≤
      ∑ i ∈ range n, (f i + f (n-1-i) + w.spread (n+1)) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have ht := w.spread_three (i+1) (n-1-i+1)
    rw [show i+1+(n-1-i+1)=n+1 by omega] at ht
    exact ht
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
    sum_range_reflect,sum_const,card_range,nsmul_eq_mul] at h
  have he : w.totalSpread (n+2) =
      (∑ i ∈ range n, f i) + w.spread 0 + w.spread (n+1) := by
    unfold totalSpread
    rw [sum_range_succ, sum_range_succ']
  linarith

/-- Sum the inequality for i and n-i over 0 < i < n, then induct. -/
theorem total_spread_bound (L : ℕ) (hL : 0 < L) :
    ((L : ℤ)+1)*w.spread 0 ≤ 3*w.totalSpread L := by
  induction L with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp [totalSpread]
      have := w.spread_nonneg 0
      omega
    · have h := w.spread_recurrence n
      push_cast
      by_cases hn : (n : ℤ) < 2
      · have := mul_nonpos_of_nonpos_of_nonneg
          (show (n : ℤ)-2 ≤ 0 by omega) (w.spread_nonneg (n+1))
        have hd := w.spread_nonneg 0
        nlinarith [mul_nonneg (Int.natCast_nonneg n) hd]
      · have ih' := ih (by omega)
        push_cast at ih'
        have hmul := mul_le_mul_of_nonneg_left ih' (show 0 ≤ (n : ℤ)-2 by omega)
        have hstep : w.totalSpread (n+2) =
            w.totalSpread (n+1) + w.spread (n+1) := sum_range_succ _ _
        apply (mul_le_mul_iff_of_pos_left (show 0 < (n : ℤ) by omega)).mp
        rw [hstep] at h ⊢
        nlinarith [w.spread_nonneg 0]


/-! ## Turning the range into repeated first coordinates -/

lemma window_center (i k : ℤ) (hk : 0 ≤ k) (hd : k*w.spread 0 ≤ w.low 0) :
    w.vertex ((w.X i + w.X (i+(2*k+1))) / 2) (i+k+1) := by
  have hsl : k*w.high 0 ≤ (k+1)*w.low 0 := by
    unfold spread at hd
    linarith
  have h₁ := (w.span_minmax i k hk).2
  have h₂ := (w.span_minmax (i+k) (k+1) (by omega)).1
  have h₃ := (w.span_minmax i (k+1) (by omega)).1
  have h₄ := (w.span_minmax (i+k+1) k hk).2
  rw [show i+k+(k+1) = i+(2*k+1) by omega] at h₂
  rw [show i+(k+1) = i+k+1 by omega] at h₃
  rw [show i+k+1+k = i+(2*k+1) by omega] at h₄
  unfold vertex
  rw [add_sub_cancel_right]
  omega

/-- Shrink the two outer endpoints towards the midpoint. -/
lemma from_long (i k y : ℤ) (hk : 0 ≤ k) (hd : k*w.spread 0 ≤ w.low 0)
    (hlo : 2*y ≤ w.X (i+(2*k+1)) - w.X i)
    (hhi : w.X (i+(2*k+1)) - w.X i ≤ 2*y+2*w.low 0) :
    w.step y k := by
  let u := (w.X i + w.X (i+(2*k+1))) / 2
  have ha := w.gap_low (i+1)
  have hb := w.gap_low (i+(2*k+1))
  unfold gap at ha hb
  rw [add_sub_cancel_right] at ha
  refine ⟨u-y,i+1,?_,?_,?_⟩
  · unfold vertex u
    rw [add_sub_cancel_right]
    omega
  · rw [sub_add_cancel, show i+1+k = i+k+1 by omega]
    exact w.window_center i k hk hd
  · rw [show i+1+2*k = i+(2*k+1) by omega]
    unfold vertex u
    omega

/-- Extend each endpoint past the nearer edge of its gap. -/
lemma from_short (i k y : ℤ) (hk : 0 ≤ k) (hd : k*w.spread 0 ≤ w.low 0)
    (hlo : w.X (i+(2*k+1)) - w.X i ≤ 2*y)
    (hhi : 2*y ≤ w.X (i+(2*k+1)) - w.X i + 2*w.low 0) :
    w.step y (k+1) := by
  let u := (w.X i + w.X (i+(2*k+1))) / 2
  have ha := w.gap_low i
  have hb := w.gap_low (i+(2*k+1)+1)
  unfold gap at ha hb
  rw [add_sub_cancel_right] at hb
  refine ⟨u-y,i,?_,?_,?_⟩
  · unfold vertex u
    omega
  · rw [sub_add_cancel, ← add_assoc]
    exact w.window_center i k hk hd
  · rw [show i+2*(k+1) = i+(2*k+1)+1 by omega]
    unfold vertex u
    rw [add_sub_cancel_right]
    omega

/-- A shared first coordinate produces one type beyond the projection
bound, since the second pair may be retained in its place. -/
def overlap (k : ℕ) (y : ℤ) : Prop :=
  (y,(k : ℤ)) ∈ w.pairs ∧ (y,(k : ℤ)+1) ∈ w.pairs

lemma overlap_of_window {k : ℕ} (hk : 2*((k : ℤ)+1) ≤ s) (y : ℤ)
    (hy : w.low k ≤ 2*y) (by' : 2*y ≤ w.high k)
    (hm : (k : ℤ)*w.spread 0 ≤ w.low 0)
    (hl : w.high k ≤ 2*y+2*w.low 0)
    (hh : 2*y ≤ w.low k+2*w.low 0) :
    w.overlap k y := by
  have bound : 0 ≤ w.low k := (w.window_bounds k _).1
  have br := w.window_le_period k (by omega)
  have h₁ := w.from_long (w.window_greatest k).choose k y (by omega) hm by' hl
  have h₂ := w.from_short (w.window_least k).choose k y (by omega) hm hy hh
  exact ⟨(w.mem_pairs _ _).mpr ⟨by omega,by omega,by omega,by omega,h₁⟩,
    (w.mem_pairs _ _).mpr ⟨by omega,by omega,by omega,hk,h₂⟩⟩

lemma overlap_interval {k : ℕ} (hk : 2*((k : ℤ)+1) ≤ s)
    (hgap : (2*(k : ℤ)+1)*w.spread 0 ≤ 2*w.low 0)
    (y : ℤ) (hy : w.low k ≤ 2*y) (by' : 2*y ≤ w.high k) :
    w.overlap k y := by
  have lo : (2*(k : ℤ)+1)*w.low 0 ≤ w.low k := (w.span_minmax _ _ (by omega)).1
  have hi : w.high k ≤ (2*(k : ℤ)+1)*w.high 0 := (w.span_minmax _ _ (by omega)).2
  have hd := w.spread_nonneg 0
  have hm : (k : ℤ)*w.spread 0 ≤ w.low 0 := by nlinarith
  have wh : w.high k - w.low k ≤ 2*w.low 0 := by
    unfold spread at hgap
    linarith
  exact w.overlap_of_window hk y hy by' hm (by omega) (by omega)


/-! ## Counting overlaps without double counting -/

/-- After L rows, retain all pairs except those in one of the first
L rows for which the immediately following row still has this column. -/
noncomputable def kept (L : ℕ) : Finset (ℤ × ℤ) :=
  w.pairs.filter fun p => (L : ℤ) ≤ p.2 ∨ (p.1,p.2+1) ∉ w.pairs

lemma kept_lower (L : ℕ) :
    r/2+1 ≤ ((w.kept L).card : ℤ) := by
  have hc : (Icc 0 (r/2) : Finset ℤ).card ≤ (w.kept L).card := by
    apply card_le_card_of_surjOn Prod.fst
    intro y hy
    obtain ⟨hy,by'⟩ := mem_Icc.mp hy
    obtain ⟨v,hv⟩ := w.column y hy (by omega)
    obtain ⟨k,hk,hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => (y,i) ∈ w.pairs)
      ⟨s,fun i h => by have := (w.mem_pairs _ _).mp h; omega⟩ ⟨v,hv⟩
    refine ⟨(y,k),mem_filter.mpr ⟨hk,Or.inr ?_⟩,rfl⟩
    intro h
    have := hmax (k+1) h
    omega
  have := col_card r w.hr.le
  omega

lemma kept_step (k : ℕ) (Y : Finset ℤ) (hy : ∀ y ∈ Y, w.overlap k y) :
    (w.kept (k+1)).card + Y.card ≤ (w.kept k).card := by
  have sub : w.kept (k+1) ⊆ w.kept k := by
    rintro ⟨y,i⟩ h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨h,?_⟩
    rcases h' with h' | h'
    · left
      simp only [Nat.cast_succ] at h'
      exact le_trans (by omega : (k : ℤ) ≤ k+1) h'
    · exact Or.inr h'
  have inj : Y.card ≤ (w.kept k \ w.kept (k+1)).card := by
    apply card_le_card_of_injOn (fun y => (y,(k : ℤ)))
    · intro y h
      obtain ⟨h₁,h₂⟩ := hy y h
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨h₁,Or.inl le_rfl⟩,?_⟩
      intro hn
      have hle : ((k+1 : ℕ) : ℤ) ≤ k := (mem_filter.mp hn).2.resolve_right (not_not.mpr h₂)
      omega
    · intro u _ v _ he
      exact congrArg Prod.fst he
  have := card_sdiff_add_card_eq_card sub
  omega

noncomputable def bonus (L : ℕ) : ℤ := w.pairs.card - ((w.kept L).card : ℤ)

lemma bonus_zero : w.bonus 0 = 0 := by
  have he : w.kept 0 = w.pairs := by
    ext ⟨y,i⟩
    rw [kept,mem_filter]
    exact ⟨And.left,fun h => ⟨h,Or.inl (by have := (w.mem_pairs _ _).mp h; simpa using this.2.2.1)⟩⟩
  simp [bonus,he]

lemma bonus_bound (L : ℕ) : r/2 + w.bonus L ≤ w.N := by
  have := w.kept_lower L
  unfold N bonus
  omega

lemma bonus_increment {k : ℕ} (hk : 2*((k : ℤ)+1) ≤ s)
    (hgap : (2*(k : ℤ)+1)*w.spread 0 ≤ 2*w.low 0)
    (hodd : (r+s)%2 = 1) :
    1 ≤ w.bonus (k+1) - w.bonus k ∧
    w.spread k ≤ 2*(w.bonus (k+1) - w.bonus k) := by
  have h := w.kept_step k (Icc ((w.low k+1)/2) (w.high k/2)) (by
    intro y hy
    obtain ⟨hl,hh⟩ := mem_Icc.mp hy
    exact w.overlap_interval hk hgap y (by omega) (by omega))
  rw [Int.card_Icc] at h
  have he := w.flat_even k hodd
  have hn := w.spread_nonneg k
  unfold spread at *
  unfold bonus
  omega

lemma bonus_sum (L : ℕ) (hL : 2*(L : ℤ) ≤ s)
    (good : ∀ k : ℕ, k < L → (2*(k : ℤ)+1)*w.spread 0 ≤ 2*w.low 0)
    (hodd : (r+s)%2 = 1) :
    (L : ℤ) ≤ w.bonus L ∧ w.totalSpread L ≤ 2*w.bonus L := by
  induction L with
  | zero => simp [totalSpread,bonus_zero]
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega) (fun i hi => good i (by omega))
    have h₃ := w.bonus_increment (k := k) (by omega) (good k (by omega)) hodd
    have he : w.totalSpread (k+1) = w.totalSpread k + w.spread k := sum_range_succ _ _
    omega


/-! ## The sparse endpoint -/

/-- In the wide-spread case, the very first pair of rows suffices. -/
lemma bonus_wide (hs : 2 ≤ s) (T : ℤ) (ht : 0 ≤ T)
    (hm : T ≤ w.low 0) (hd : T ≤ w.spread 0) :
    T ≤ 2*w.bonus 1 := by
  have hL : 0 ≤ w.low 0 := by omega
  have hM := w.window_le_period 0 (by omega)
  have h := w.kept_step 0 (Icc ((w.low 0+1)/2) ((w.low 0+T)/2)) (by
    intro y hy
    obtain ⟨hl,hh⟩ := mem_Icc.mp hy
    have b : 2*y ≤ w.high 0 := by unfold spread at hd; omega
    have hshort := w.from_short (w.window_least 0).choose 0 y (by omega)
      (by simpa using hL) (by
        change w.window 0 _ ≤ 2*y
        exact le_trans (le_refl (w.low 0)) (by omega)) (by
        change 2*y ≤ w.window 0 _ + 2*w.low 0
        change 2*y ≤ w.low 0 + 2*w.low 0
        omega)
    let i := (w.window_greatest 0).choose
    have hlarge : 2*y ≤ w.X (i+1) - w.X i := by
      change 2*y ≤ w.window 0 i at b
      simpa only [window,span,Nat.cast_zero,mul_zero,zero_add] using b
    have hpure : w.step y 0 := by
      refine ⟨w.X i,i+1,?_,?_,?_⟩ <;>
        simp only [vertex,add_sub_cancel_right,mul_zero,add_zero] <;> omega
    simp only [overlap,Nat.cast_zero]
    exact ⟨(w.mem_pairs _ _).mpr ⟨by omega,by omega,by omega,by omega,hpure⟩,
      (w.mem_pairs _ _).mpr ⟨by omega,by omega,by omega,by omega,hshort⟩⟩)
  rw [Int.card_Icc,show (0 : ℕ)+1 = 1 by rfl] at h
  have := w.bonus_zero
  unfold bonus at *
  omega

/-- Select the initial segment where odd-window intervals are guaranteed
to overlap. If it ends early, the sum of their spreads already suffices. -/
lemma bonus_narrow (hs : 2 ≤ s) (T : ℤ) (ht : T ≤ s)
    (hm : 3*T ≤ w.low 0) (hd : w.spread 0 < T)
    (hodd : (r+s)%2 = 1) : ∃ L, T/2 ≤ w.bonus L := by
  have hn := w.spread_nonneg 0
  let R := (s/2).toNat
  have hR : (R : ℤ) = s/2 := by unfold R; omega
  let stop := fun k : ℕ => k = R ∨ 2*w.low 0 < (2*(k : ℤ)+1)*w.spread 0
  have hex : ∃ k, stop k := ⟨R,Or.inl rfl⟩
  let L := Nat.find hex
  have hle : L ≤ R := Nat.find_min' hex (Or.inl rfl)
  have hstop : L = R ∨ 2*w.low 0 < (2*(L : ℤ)+1)*w.spread 0 := Nat.find_spec hex
  have good (i : ℕ) (hi : i < L) :
      (2*(i : ℤ)+1)*w.spread 0 ≤ 2*w.low 0 := by
    by_contra! h
    exact Nat.find_min hex hi (Or.inr h)
  have hbonus := w.bonus_sum L (by omega) good hodd
  refine ⟨L,?_⟩
  rcases hstop with he | hgap
  · omega
  · have hL : 0 < L := by
      by_contra! h
      have h0 : (L : ℤ) = 0 := by omega
      rw [h0,mul_zero,zero_add,one_mul] at hgap
      omega
    have hspread := w.total_spread_bound L hL
    have : T ≤ 2*w.bonus L := by nlinarith [hbonus.2]
    omega


/-- A quantitative gain beyond the horizontal projection. -/
theorem sparse_lower (T : ℤ) (ht : 0 ≤ T) (bt : T ≤ s)
    (hodd : (r+s)%2 = 1) (gaps : ∀ i, 3*T ≤ w.gap i) :
    r/2 + T/2 ≤ w.N := by
  have hm : 3*T ≤ w.low 0 := by
    unfold low
    rw [window_zero]
    exact gaps _
  have base := w.baseline
  by_cases h : s < 2
  · omega
  rcases le_or_gt T (w.spread 0) with hd | hd
  · have := w.bonus_wide (by omega) T ht (by omega) hd
    have := w.bonus_bound 1
    omega
  · obtain ⟨L,hL⟩ := w.bonus_narrow (by omega) T bt hm hd hodd
    have := w.bonus_bound L
    omega

/-- The gap hypothesis has no upper bound or divisibility requirement
on the individual gaps. -/
theorem sparse_endpoint (hodd : (r+s)%2 = 1) (gaps : ∀ i, 6*(s/2) ≤ w.gap i) :
    (r+s-1)/2 ≤ w.N := by
  have hs := w.hs
  have := w.sparse_lower (2*(s/2)) (by omega) (by omega) hodd
    (fun i => by have := gaps i; omega)
  omega

#print axioms sparse_lower
#print axioms sparse_endpoint


/-! ## A second criterion using local balance -/

/-- For each odd width, some window has even sum. Otherwise advancing
by that width s times would flip parity s times, but would also advance
an odd number of periods. -/
lemma some_even_window (k : ℕ) (hodd : (r+s)%2 = 1) :
    ∃ i, w.window k i % 2 = 0 := by
  by_contra! hall
  have ho (i : ℤ) : (w.X (i + (2*k+1)) - w.X i)%2 = 1 := by
    have := hall i
    unfold window span at this
    omega
  have iter (n : ℕ) :
      (w.X ((n : ℤ)*(2*k+1)) - w.X 0 - (n : ℤ))%2 = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      have := ho ((n : ℤ)*(2*k+1))
      omega
  have he := iter s.toNat
  rw [Int.toNat_of_nonneg w.hs.le,mul_comm s (2*(k : ℤ)+1)] at he
  have hp := w.periodic_mul 0 (2*k+1)
  rw [zero_add,show (2*(k : ℤ)+1)*r = 2*((k : ℤ)*r)+r by ring] at hp
  omega

/-- Balance is checked at each centre, comparing k gaps to the left and
k to the right. Their difference may be as large as the central gap. -/
def balancedAt (k : ℕ) (i : ℤ) : Prop :=
  |w.span i k - w.span (i+k+1) k| ≤ w.gap (i+k+1)

lemma balanced_overlap (k : ℕ) (hk : 2*((k : ℤ)+1) ≤ s)
    (hodd : (r+s)%2 = 1) (hbal : ∀ i, w.balancedAt k i) :
    ∃ y, w.overlap k y := by
  obtain ⟨i,he⟩ := w.some_even_window k hodd
  let y := w.window k i / 2
  have hu : 2*y = w.window k i := by unfold y; omega
  have hl : 0 ≤ w.window k i := (w.window_bounds _ _).1
  have hh := (w.le_high k i).trans (w.window_le_period k (by omega))
  have hcent := abs_le.mp (hbal i)
  unfold span gap at hcent
  rw [add_sub_cancel_right,show i+(k : ℤ)+1+k = i+(2*k+1) by omega] at hcent
  have hm : w.vertex (w.X i + y) (i+k+1) := by
    unfold window span at hu
    unfold vertex
    rw [add_sub_cancel_right]
    omega
  have hleft (j : ℤ) : w.vertex (w.X j) j :=
    ⟨w.mono (by omega),le_rfl⟩
  have hright (j : ℤ) : w.vertex (w.X j) (j+1) := by
    unfold vertex
    rw [add_sub_cancel_right]
    exact ⟨le_rfl,w.mono (by omega)⟩
  have hfinal : w.X i + 2*y = w.X (i+(2*k+1)) := by
    unfold window span at hu
    omega
  refine ⟨y,(w.mem_pairs _ _).mpr ⟨by omega,by omega,by omega,by omega,
    w.X i,i+1,hright i,?_,?_⟩,
    (w.mem_pairs _ _).mpr ⟨by omega,by omega,by omega,hk,w.X i,i,hleft i,?_,?_⟩⟩
  · rw [show i+1+(k : ℤ)=i+k+1 by omega]
    exact hm
  · rw [hfinal,show i+1+2*(k : ℤ)=i+(2*k+1) by omega]
    exact hleft _
  · rw [← add_assoc]
    exact hm
  · rw [hfinal,show i+2*((k : ℤ)+1)=i+(2*k+1)+1 by omega]
    exact hright _

theorem balanced_endpoint (hodd : (r+s)%2 = 1)
    (hbal : ∀ k : ℕ, 2*((k : ℤ)+1) ≤ s → ∀ i, w.balancedAt k i) :
    (r+s-1)/2 ≤ w.N := by
  have gain (L : ℕ) (hL : 2*(L : ℤ) ≤ s) : (L : ℤ) ≤ w.bonus L := by
    induction L with
    | zero => simp [bonus_zero]
    | succ k ih =>
      have h := ih (by omega)
      have hk : 2*((k : ℤ)+1) ≤ s := by omega
      obtain ⟨y,hy⟩ := w.balanced_overlap k hk hodd (hbal k hk)
      have hs := w.kept_step k {y} (by simpa using hy)
      rw [card_singleton] at hs
      unfold bonus at *
      omega
  have hs := w.hs
  have hg := gain (s/2).toNat (by omega)
  have := w.bonus_bound (s/2).toNat
  omega

#print axioms balanced_endpoint

end Circle
end BinaryCircle
