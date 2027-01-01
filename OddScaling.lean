import SparseGaps
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval

/-!
# Exact counts under simultaneous odd dilations

The words are encoded as in OddDilation. No parity assumptions on the seed.
-/

namespace BinaryCircle
open Finset
namespace Circle

variable {r s : ℤ} (w : Circle r s)


/-! ## The interval test, with the scale isolated -/

private lemma three_intervals (l₀ u₀ l₁ u₁ l₂ u₂ x : ℤ)
    (h₀ : l₀ ≤ u₀) (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) :
    (∃ t : ℤ, (l₀ ≤ t ∧ t ≤ u₀) ∧ (l₁ ≤ t+x ∧ t+x ≤ u₁) ∧
      (l₂ ≤ t+2*x ∧ t+2*x ≤ u₂)) ↔
    2*(l₁-u₀) ≤ 2*x ∧ 2*(l₂-u₁) ≤ 2*x ∧ l₂-u₀ ≤ 2*x ∧
    2*x ≤ 2*(u₁-l₀) ∧ 2*x ≤ 2*(u₂-l₁) ∧ 2*x ≤ u₂-l₀ := by
  constructor
  · rintro ⟨t,h,h',h''⟩
    omega
  · intro h
    exact ⟨max l₀ (max (l₁-x) (l₂-2*x)),by omega⟩

/-- All bounds on the doubled first coordinate are a fixed integer
multiplied by a. -/
def fits (a x y i : ℤ) : Prop :=
  a*(2*(w.X (i+y-1) - w.X i)) ≤ 2*x ∧
  a*(2*(w.X (i+2*y-1) - w.X (i+y))) ≤ 2*x ∧
  a*(w.X (i+2*y-1) - w.X i) ≤ 2*x ∧
  2*x ≤ a*(2*(w.X (i+y) - w.X (i-1))) ∧
  2*x ≤ a*(2*(w.X (i+2*y) - w.X (i+y-1))) ∧
  2*x ≤ a*(w.X (i+2*y) - w.X (i-1))

variable {a b : ℤ} (ha : 0 < a) (hb : 0 < b)

lemma stretch_fit (x y : ℤ) :
    (x,y) ∈ (w.stretch a ha).pairs ↔
    a*0 ≤ 2*x ∧ 2*x ≤ a*r ∧ 0 ≤ y ∧ 2*y ≤ s ∧ ∃ i, w.fits a x y i := by
  have h (j : ℤ) : a*w.X (j-1) ≤ a*w.X j :=
    mul_le_mul_of_nonneg_left (w.mono (by omega)) ha.le
  have box (i : ℤ) : (∃ t, (w.stretch a ha).vertex t i ∧
      (w.stretch a ha).vertex (t+x) (i+y) ∧
      (w.stretch a ha).vertex (t+2*x) (i+2*y)) ↔ w.fits a x y i := by
    unfold vertex fits
    simp only [stretch, mul_left_comm a 2, mul_sub]
    simpa only [mul_sub] using three_intervals _ _ _ _ _ _ x (h i) (h (i+y)) (h (i+2*y))
  rw [mem_pairs]
  constructor
  · rintro ⟨hx,bx,hy,by',t,i,h₀,h₁,h₂⟩
    exact ⟨by rw [mul_zero]; omega,bx,hy,by',i,(box i).mp ⟨t,h₀,h₁,h₂⟩⟩
  · rintro ⟨hx,bx,hy,by',i,hi⟩
    obtain ⟨t,h₀,h₁,h₂⟩ := (box i).mpr hi
    rw [mul_zero] at hx
    exact ⟨by omega,bx,hy,by',t,i,h₀,h₁,h₂⟩

lemma base_fit (x y : ℤ) :
    (x,y) ∈ w.pairs ↔
    1*0 ≤ 2*x ∧ 2*x ≤ 1*r ∧ 0 ≤ y ∧ 2*y ≤ s ∧ ∃ i, w.fits 1 x y i := by
  have h : w.pairs = (w.stretch 1 (by decide)).pairs := by
    ext ⟨u,v⟩
    simp only [mem_pairs,step,vertex,stretch,one_mul]
  rw [h,w.stretch_fit]

/-- A comparison that transfers every lower and upper bound. -/
def carries (a x b z : ℤ) : Prop :=
  (∀ t : ℤ, a*t ≤ 2*x → b*t ≤ 2*z) ∧ (∀ t : ℤ, 2*x ≤ a*t → 2*z ≤ b*t)

lemma carry_fit {x z y : ℤ} (hc : carries a x b z)
    (h : a*0 ≤ 2*x ∧ 2*x ≤ a*r ∧ 0 ≤ y ∧ 2*y ≤ s ∧ ∃ i, w.fits a x y i) :
    b*0 ≤ 2*z ∧ 2*z ≤ b*r ∧ 0 ≤ y ∧ 2*y ≤ s ∧ ∃ i, w.fits b z y i := by
  obtain ⟨hx,bx,hy,by',i,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨hc.1 _ hx,hc.2 _ bx,hy,by',i,hc.1 _ h₀,hc.1 _ h₁,hc.1 _ h₂,
    hc.2 _ h₃,hc.2 _ h₄,hc.2 _ h₅⟩

lemma transfer_pair {x z y : ℤ} (hc : carries a x b z)
    (h : (x,y) ∈ (w.stretch a ha).pairs) : (z,y) ∈ (w.stretch b hb).pairs :=
  (w.stretch_fit hb _ _).mpr (w.carry_fit hc ((w.stretch_fit ha _ _).mp h))


lemma carries_exact (ha : 0 < a) (u : ℤ) : carries a (a*u) 1 u := by
  unfold carries
  rw [show 2*(a*u) = a*(2*u) by ring]
  exact ⟨fun t h => by rw [one_mul]; exact (mul_le_mul_iff_of_pos_left ha).mp h,
    fun t h => by rw [one_mul]; exact (mul_le_mul_iff_of_pos_left ha).mp h⟩

theorem exact_multiple (x y : ℤ) :
    (a*x,y) ∈ (w.stretch a ha).pairs ↔ (x,y) ∈ w.pairs := by
  refine ⟨fun h => ?_,w.stretch_mem ha⟩
  exact (w.base_fit _ _).mpr
    (w.carry_fit (carries_exact ha x) ((w.stretch_fit ha _ _).mp h))

lemma carries_band {x z j : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : a*j < 2*x) (h₂ : 2*x < a*(j+1))
    (h₃ : b*j ≤ 2*z) (h₄ : 2*z ≤ b*(j+1)) : carries a x b z := by
  constructor
  · intro t ht
    have : t < j+1 := (mul_lt_mul_iff_of_pos_left ha).mp (ht.trans_lt h₂)
    exact le_trans (mul_le_mul_of_nonneg_left (show t ≤ j by omega) hb.le) h₃
  · intro t ht
    have : j < t := (mul_lt_mul_iff_of_pos_left ha).mp (h₁.trans_le ht)
    exact le_trans h₄ (mul_le_mul_of_nonneg_left (show j+1 ≤ t by omega) hb.le)

/-- Nearest-integer retraction of the first coordinate, valid at odd scale. -/
def nearest (a x : ℤ) : ℤ := x/a + if 2*(x%a) < a then 0 else 1

theorem retract (ho : a%2 = 1) {x y : ℤ}
    (h : (x,y) ∈ (w.stretch a ha).pairs) : (nearest a x,y) ∈ w.pairs := by
  have hx := Int.emod_add_mul_ediv x a
  have hr := Int.emod_nonneg x ha.ne'
  have hu := Int.emod_lt_of_pos x ha
  by_cases he : x%a = 0
  · unfold nearest
    rw [he,ite_eq_left (by omega : 2*(0 : ℤ)<a),add_zero]
    apply (w.exact_multiple ha _ _).mp
    rwa [show a*(x/a)=x by omega]
  have hrp : 0 < x%a := by omega
  apply (w.base_fit _ _).mpr
  refine w.carry_fit (a := a) (x := x) ?_ ((w.stretch_fit ha _ _).mp h)
  unfold nearest
  split
  · apply carries_band (j := 2*(x/a)) ha (by decide)
    all_goals linarith
  · have : a < 2*(x%a) := by omega
    apply carries_band (j := 2*(x/a)+1) ha (by decide)
    all_goals linarith

/-- All incidence relations between rows survive odd dilation in both
directions. An entire family may use the very same preimage column. -/
theorem common_column (ho : a%2 = 1) (S : Set ℤ) :
    (∃ x, ∀ y ∈ S, (x,y) ∈ (w.stretch a ha).pairs) ↔
    (∃ x, ∀ y ∈ S, (x,y) ∈ w.pairs) := by
  exact ⟨fun ⟨x,h⟩ => ⟨nearest a x,fun y hy => w.retract ha ho (h y hy)⟩,
    fun ⟨x,h⟩ => ⟨a*x,fun y hy => w.stretch_mem ha (h y hy)⟩⟩

/-- The two nonzero residue classes of the threefold expansion represent
the two open half-intervals between consecutive base integers. -/
lemma first_half {d u : ℤ} (hd : 0 < d) (hd' : 2*d < a) (y : ℤ) :
    (a*u+d,y) ∈ (w.stretch a ha).pairs ↔
    (3*u+1,y) ∈ (w.stretch 3 (by decide)).pairs := by
  have lo : a*(2*u) < 2*(a*u+d) := by linarith
  have hi : 2*(a*u+d) < a*(2*u+1) := by linarith
  have lo' : 3*(2*u) < 2*(3*u+1) := by omega
  have hi' : 2*(3*u+1) < 3*(2*u+1) := by omega
  exact ⟨w.transfer_pair ha (by decide) (carries_band ha (by decide) lo hi lo'.le hi'.le),
    w.transfer_pair (by decide) ha (carries_band (by decide) ha lo' hi' lo.le hi.le)⟩

lemma second_half {d u : ℤ} (hd : a < 2*d) (hd' : d < a) (y : ℤ) :
    (a*u+d,y) ∈ (w.stretch a ha).pairs ↔
    (3*u+2,y) ∈ (w.stretch 3 (by decide)).pairs := by
  have lo : a*(2*u+1) < 2*(a*u+d) := by linarith
  have hi : 2*(a*u+d) < a*(2*u+1+1) := by linarith
  have lo' : 3*(2*u+1) < 2*(3*u+2) := by omega
  have hi' : 2*(3*u+2) < 3*(2*u+1+1) := by omega
  exact ⟨w.transfer_pair ha (by decide) (carries_band ha (by decide) lo hi lo'.le hi'.le),
    w.transfer_pair (by decide) ha (carries_band (by decide) ha lo' hi' lo.le hi.le)⟩


/-! ## Counting the residue classes -/

def portion (P : Finset (ℤ × ℤ)) (a d : ℤ) : ℤ :=
  ((P.filter (fun p => p.1%a = d)).card : ℤ)

lemma portions_total (P : Finset (ℤ × ℤ)) (ha : 0 < a) :
    ∑ d ∈ Ico 0 a, portion P a d = (P.card : ℤ) := by
  have h : ∀ p ∈ P, p.1%a ∈ Ico 0 a :=
    fun p _ => mem_Ico.mpr ⟨Int.emod_nonneg _ ha.ne',Int.emod_lt_of_pos _ ha⟩
  simpa [portion] using
    (sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1%a)
      (s := P) (t := Ico 0 a) h (fun _ => (1 : ℤ)))

lemma portion_one (P : Finset (ℤ × ℤ)) : portion P 1 0 = (P.card : ℤ) := by
  simp [portion]

lemma class_eq {P Q : Finset (ℤ × ℤ)} {d e : ℤ}
    (hd : 0 ≤ d ∧ d < a) (he : 0 ≤ e ∧ e < b)
    (h : ∀ u y : ℤ, (a*u+d,y) ∈ P ↔ (b*u+e,y) ∈ Q) :
    portion P a d = portion Q b e := by
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have step (x y : ℤ) (hxy : (x,y) ∈ P) (hx : x%a = d) :
      (b*(x/a)+e,y) ∈ Q := by
    apply (h (x/a) y).mp
    rw [show a*(x/a)+d = x by have := Int.emod_add_mul_ediv x a; omega]
    exact hxy
  have step' (x y : ℤ) (hxy : (x,y) ∈ Q) (hx : x%b = e) :
      (a*(x/b)+d,y) ∈ P := by
    apply (h (x/b) y).mpr
    rw [show b*(x/b)+e = x by have := Int.emod_add_mul_ediv x b; omega]
    exact hxy
  unfold portion
  congr 1
  apply card_bij' (fun p _ => (b*(p.1/a)+e,p.2)) (fun p _ => (a*(p.1/b)+d,p.2))
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hp,hx⟩ := mem_filter.mp hxy
    refine mem_filter.mpr ⟨step x y hp hx,?_⟩
    change (b*(x/a)+e)%b = e
    rw [add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt he.1 he.2]
  · rintro ⟨x,y⟩ hxy
    have hx : x%a = d := (mem_filter.mp hxy).2
    change (a*((b*(x/a)+e)/b)+d,y) = (x,y)
    rw [add_comm (b*(x/a)),Int.add_mul_ediv_left _ _ hb.ne',
      Int.ediv_eq_zero_of_lt he.1 he.2,zero_add,add_comm,← hx,Int.emod_add_mul_ediv]
  · rintro ⟨x,y⟩ hxy
    have hx : x%b = e := (mem_filter.mp hxy).2
    change (b*((a*(x/b)+d)/a)+e,y) = (x,y)
    rw [add_comm (a*(x/b)),Int.add_mul_ediv_left _ _ ha.ne',
      Int.ediv_eq_zero_of_lt hd.1 hd.2,zero_add,add_comm,← hx,Int.emod_add_mul_ediv]
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hp,hx⟩ := mem_filter.mp hxy
    refine mem_filter.mpr ⟨step' x y hp hx,?_⟩
    change (a*(x/b)+d)%a = d
    rw [add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hd.1 hd.2]

lemma old_count :
    portion (w.stretch a ha).pairs a 0 = (w.pairs.card : ℤ) := by
  rw [← portion_one w.pairs]
  apply class_eq ⟨le_rfl,ha⟩ ⟨le_rfl,by decide⟩
  intro u y
  simpa only [add_zero,one_mul] using w.exact_multiple ha u y

lemma split_sum (f : ℤ → ℤ) (lo mid hi : ℤ) (h : lo ≤ mid) (h' : mid ≤ hi) :
    ∑ i ∈ Ico lo hi, f i =
      ∑ i ∈ Ico lo mid, f i + ∑ i ∈ Ico mid hi, f i := by
  have hd : Disjoint (Ico lo mid : Finset ℤ) (Ico mid hi) := by
    apply disjoint_left.mpr
    intro i hl hr
    have := mem_Ico.mp hl
    have := mem_Ico.mp hr
    omega
  have hu : (Ico lo hi : Finset ℤ) = Ico lo mid ∪ Ico mid hi := by
    ext i
    simp only [mem_union,mem_Ico]
    omega
  rw [hu,sum_union hd]

lemma single_affine_aux (ho : a%2 = 1) :
    ((w.stretch a ha).pairs.card : ℤ) =
      w.pairs.card + (a/2) *
      (portion (w.stretch 3 (by decide)).pairs 3 1 +
       portion (w.stretch 3 (by decide)).pairs 3 2) := by
  let f := portion (w.stretch a ha).pairs a
  let g := portion (w.stretch 3 (by decide)).pairs 3
  have h0 : ∑ i ∈ Ico 0 1, f i = (w.pairs.card : ℤ) := by
    have : (Ico 0 1 : Finset ℤ) = {0} := by
      ext i
      simp only [mem_Ico,mem_singleton]
      omega
    rw [this,sum_singleton]
    exact w.old_count ha
  have h1 : ∑ i ∈ Ico 1 (a/2+1), f i = (a/2)*g 1 := by
    calc
      _ = ∑ _i ∈ Ico 1 (a/2+1), g 1 := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨hi,bi⟩ := mem_Ico.mp hi
        exact class_eq ⟨by omega,by omega⟩ ⟨by decide,by decide⟩
          (fun _ y => w.first_half ha (by omega) (by omega) y)
      _ = _ := by
        rw [sum_const,Int.card_Ico,nsmul_eq_mul,
          show (((a/2+1-1).toNat : ℕ) : ℤ) = a/2 by omega]
  have h2 : ∑ i ∈ Ico (a/2+1) a, f i = (a/2)*g 2 := by
    calc
      _ = ∑ _i ∈ Ico (a/2+1) a, g 2 := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨hi,bi⟩ := mem_Ico.mp hi
        exact class_eq ⟨by omega,by omega⟩ ⟨by decide,by decide⟩
          (fun _ y => w.second_half ha (by omega) (by omega) y)
      _ = _ := by
        rw [sum_const,Int.card_Ico,nsmul_eq_mul,
          show (((a-(a/2+1)).toNat : ℕ) : ℤ) = a/2 by omega]
  rw [← portions_total _ ha, split_sum f 0 1 a (by omega) (by omega),
    split_sum f 1 (a/2+1) a (by omega) (by omega),h0,h1,h2,mul_add]

theorem one_axis (ho : a%2 = 1) :
    (w.stretch a ha).N =
    w.N + (a/2)*((w.stretch 3 (by decide)).N - w.N) := by
  have h3 := w.single_affine_aux (a := 3) (by decide) (by decide)
  rw [show (3 : ℤ) / 2 = 1 by decide,one_mul] at h3
  unfold N
  rw [w.single_affine_aux ha ho,h3]
  ring


/-! ## Two simultaneous expansions -/

lemma swap_N : w.swap.N = w.N := by
  have hc : w.swap.pairs.card = w.pairs.card := by
    refine card_bij' (fun p _ => (p.2,p.1)) (fun p _ => (p.2,p.1)) ?_ ?_ ?_ ?_
    · exact fun ⟨y,x⟩ h => (w.swap_mem x y).mp h
    · exact fun ⟨x,y⟩ h => (w.swap_mem x y).mpr h
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  unfold N
  rw [hc]

lemma swap_Y (j : ℤ) : w.swap.Y j = w.X j := by
  have h (k : ℤ) : w.swap.Y j ≤ k ↔ w.X j ≤ k := by
    rw [w.swap.Y_le_iff]
    change j < w.Y k ↔ w.X j ≤ k
    have := w.Y_le_iff k j
    omega
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

lemma stretch_Y (x : ℤ) : (w.stretch a ha).Y x = w.Y (x/a) := by
  have h (j : ℤ) : (w.stretch a ha).Y x ≤ j ↔ w.Y (x/a) ≤ j := by
    rw [Y_le_iff,Y_le_iff,Int.ediv_lt_iff_lt_mul ha,mul_comm (w.X j)]
    rfl
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

noncomputable def vertical (b : ℤ) (hb : 0 < b) : Circle r (b*s) :=
  (w.swap.stretch b hb).swap

noncomputable def both (a b : ℤ) (ha : 0 < a) (hb : 0 < b) : Circle (a*r) (b*s) :=
  (w.stretch a ha).vertical b hb

lemma vertical_X (j : ℤ) : (w.vertical b hb).X j = w.X (j/b) := by
  change (w.swap.stretch b hb).Y j = _
  rw [stretch_Y,swap_Y]

lemma both_X (j : ℤ) : (w.both a b ha hb).X j = a*w.X (j/b) := by
  unfold both
  rw [vertical_X]
  rfl

theorem commute : (w.both a b ha hb).pairs = ((w.vertical b hb).stretch a ha).pairs := by
  ext ⟨x,y⟩
  simp only [mem_pairs,step,vertex,both_X,stretch,vertical_X]

theorem both_x (x y : ℤ) :
    (a*x,y) ∈ (w.both a b ha hb).pairs ↔ (x,y) ∈ (w.vertical b hb).pairs := by
  rw [commute,exact_multiple]

lemma vertical_y (x y : ℤ) :
    (x,b*y) ∈ (w.vertical b hb).pairs ↔ (x,y) ∈ w.pairs := by
  unfold vertical
  rw [swap_mem,exact_multiple,swap_mem]

theorem both_y (x y : ℤ) :
    (x,b*y) ∈ (w.both a b ha hb).pairs ↔ (x,y) ∈ (w.stretch a ha).pairs := by
  exact (w.stretch a ha).vertical_y hb x y

theorem both_retract (ho : a%2 = 1) (ho' : b%2 = 1) {x y : ℤ}
    (h : (x,y) ∈ (w.both a b ha hb).pairs) :
    (nearest a x,nearest b y) ∈ w.pairs := by
  rw [commute] at h
  have h' := (w.vertical b hb).retract ha ho h
  unfold vertical at h'
  rw [swap_mem] at h'
  exact (w.swap_mem _ _).mp (w.swap.retract hb ho' h')


/-! ## The step of a doubled word lies on the rescaled grid -/

lemma both_vertex {x y : ℤ} (h : (w.both a b ha hb).vertex x y) :
    a ∣ x ∨ b ∣ y := by
  by_cases hdiv : b ∣ y
  · exact Or.inr hdiv
  have hm : 0 < y%b := by
    have := Int.emod_nonneg y hb.ne'
    rw [Int.dvd_iff_emod_eq_zero] at hdiv
    omega
  have he : (y-1)/b = y/b := by
    apply le_antisymm (Int.ediv_le_ediv hb (by omega))
    rw [Int.le_ediv_iff_mul_le hb,mul_comm]
    have := Int.emod_add_mul_ediv y b
    omega
  unfold vertex at h
  rw [both_X,both_X,he] at h
  exact Or.inl ⟨w.X (y/b),le_antisymm h.2 h.1⟩

private lemma div_two {d p x : ℤ} (hp : d ∣ p) (hq : d ∣ p+x) : d ∣ 2*x := by
  have : d ∣ x := by simpa using Int.dvd_sub hq hp
  exact dvd_mul_of_dvd_right this _

theorem grid_two {x y : ℤ} (h : (x,y) ∈ (w.both a b ha hb).pairs) :
    a ∣ 2*x ∨ b ∣ 2*y := by
  obtain ⟨_,_,_,_,u,v,h₀,h₁,h₂⟩ := (mem_pairs _ _ _).mp h
  have p := w.both_vertex ha hb h₀
  have q := w.both_vertex ha hb h₁
  have r' := w.both_vertex ha hb h₂
  rw [show u+2*x=u+x+x by omega,show v+2*y=v+y+y by omega] at r'
  rcases p with p|p <;> rcases q with q|q <;> rcases r' with z|z
  · exact Or.inl (div_two p q)
  · exact Or.inl (div_two p q)
  · exact Or.inl (by simpa [two_mul,add_assoc] using Int.dvd_sub z p)
  · exact Or.inr (div_two q z)
  · exact Or.inl (div_two q z)
  · exact Or.inr (by simpa [two_mul,add_assoc] using Int.dvd_sub z p)
  · exact Or.inr (div_two p q)
  · exact Or.inr (div_two p q)

private lemma odd_cancel (ho : a%2 = 1) {x : ℤ} (h : a ∣ 2*x) : a ∣ x := by
  obtain ⟨t,ht⟩ := h
  refine ⟨x-(a/2)*t,?_⟩
  calc
    x = (a-2*(a/2))*x := by rw [show a-2*(a/2) = 1 by omega,one_mul]
    _ = a*x - (a/2)*(2*x) := by ring
    _ = a*(x-(a/2)*t) := by rw [ht]; ring

theorem grid (ho : a%2 = 1) (ho' : b%2 = 1) {x y : ℤ}
    (h : (x,y) ∈ (w.both a b ha hb).pairs) : a ∣ x ∨ b ∣ y :=
  (w.grid_two ha hb h).imp (odd_cancel ho) (odd_cancel ho')


/-! ## No interaction term -/

def fresh (P : Finset (ℤ × ℤ)) (a : ℤ) : ℤ :=
  ((P.filter (fun p => ¬ p.1%a = 0)).card : ℤ)

lemma fresh_old (P : Finset (ℤ × ℤ)) (a : ℤ) :
    fresh P a + portion P a 0 = (P.card : ℤ) := by
  unfold fresh portion
  rw [add_comm,← Nat.cast_add,card_filter_add_card_filter_not]

lemma both_fresh (ho : a%2 = 1) (ho' : b%2 = 1) :
    fresh (w.both a b ha hb).pairs a = fresh (w.stretch a ha).pairs a := by
  let P := (w.both a b ha hb).pairs
  have scale (x y : ℤ) (h : (x,y) ∈ P) (hx : ¬ x%a = 0) : b*(y/b) = y :=
    Int.mul_ediv_cancel' ((w.grid ha hb ho ho' h).resolve_left
      (fun hdiv => hx (Int.dvd_iff_emod_eq_zero.mp hdiv)))
  unfold fresh
  congr 1
  refine card_bij' (fun p _ => (p.1,p.2/b)) (fun p _ => (p.1,b*p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hp,hx⟩ := mem_filter.mp hxy
    refine mem_filter.mpr ⟨(w.both_y ha hb x (y/b)).mp ?_,hx⟩
    rwa [scale x y hp hx]
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hp,hx⟩ := mem_filter.mp hxy
    exact mem_filter.mpr ⟨(w.both_y ha hb x y).mpr hp,hx⟩
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hp,hx⟩ := mem_filter.mp hxy
    change (x,b*(y/b)) = (x,y)
    rw [scale x y hp hx]
  · rintro ⟨x,y⟩ _
    change (x,b*y/b) = (x,y)
    rw [Int.mul_ediv_cancel_left y hb.ne']

theorem additive (ho : a%2 = 1) (ho' : b%2 = 1) :
    (w.both a b ha hb).N + w.N = (w.stretch a ha).N + (w.vertical b hb).N := by
  have p := fresh_old (w.both a b ha hb).pairs a
  have q := fresh_old (w.stretch a ha).pairs a
  rw [w.both_fresh ha hb ho ho',w.commute ha hb,old_count] at p
  rw [old_count] at q
  unfold N
  rw [w.commute ha hb]
  omega

theorem vertical_affine (ho' : b%2 = 1) :
    (w.vertical b hb).N =
    w.N + (b/2)*((w.vertical 3 (by decide)).N - w.N) := by
  unfold vertical
  rw [swap_N,swap_N,w.swap.one_axis hb ho',swap_N]

/-- The three measurements at (1,1), (3,1), (1,3) suffice for all odd scales. -/
theorem both_affine (ho : a%2 = 1) (ho' : b%2 = 1) :
    (w.both a b ha hb).N = w.N +
      (a/2)*((w.stretch 3 (by decide)).N - w.N) +
      (b/2)*((w.vertical 3 (by decide)).N - w.N) := by
  have h := w.additive ha hb ho ho'
  rw [w.one_axis ha ho,w.vertical_affine hb ho'] at h
  omega


/-! ## A sharper endpoint consequence

First derive the even-run case of Schubr's theorem by projecting an odd
column of a doubled word and interpolating its two neighboring columns.
The augmented statement works for an even total length as well.
-/

lemma even_diff (he : ∀ i, w.gap i % 2 = 0) (i j : ℤ) :
    (w.X j - w.X i)%2 = 0 := by
  have h (k : ℤ) : (w.X k - w.X 0)%2 = 0 := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h' := he ((n : ℤ)+1)
      unfold gap at h'
      rw [add_sub_cancel_right] at h'
      omega
    | pred n ih =>
      have h' := he (-(n : ℤ))
      unfold gap at h'
      omega
  have := h i
  have := h j
  omega

lemma half_even (he : ∀ i, w.gap i % 2 = 0) (x y : ℤ)
    (hx : 0 ≤ x) (bx : 2*(x+1) ≤ r)
    (h : (2*x+1,y) ∈ (w.stretch 2 (by decide)).pairs) :
    (x,y) ∈ w.pairs ∧ (x+1,y) ∈ w.pairs := by
  obtain ⟨_,_,hy,by',i,hi⟩ := (w.stretch_fit (by decide) _ _).mp h
  have p := w.even_diff he i (i+2*y-1)
  have q := w.even_diff he (i-1) (i+2*y)
  unfold fits at hi
  constructor <;> apply (w.base_fit _ _).mpr <;>
    refine ⟨by omega,by omega,hy,by',i,?_⟩ <;> unfold fits <;> omega

theorem even_runs (he : ∀ i, w.gap i % 2 = 0) : r/2 + s/2 ≤ w.N := by
  have gain (L : ℕ) (hL : 2*(L : ℤ) ≤ r) : (L : ℤ) ≤ w.swap.bonus L := by
    induction L with
    | zero => simp [bonus_zero]
    | succ k ih =>
      have h := ih (by omega)
      have hk : 2*((k : ℤ)+1) ≤ r := by omega
      obtain ⟨y,hy⟩ := (w.stretch 2 (by decide)).column (2*k+1) (by omega) (by omega)
      obtain ⟨a',b'⟩ := w.half_even he k y (by omega) hk hy
      have hover : w.swap.overlap k y :=
        ⟨(w.swap_mem _ _).mpr a',(w.swap_mem _ _).mpr b'⟩
      have hs := w.swap.kept_step k {y} (by simpa using hover)
      rw [card_singleton] at hs
      unfold bonus at *
      omega
  have hr := w.hr
  have h := gain (r/2).toNat (by omega)
  have g := w.swap.bonus_bound (r/2).toNat
  rw [swap_N] at g
  omega

lemma gaps_no_band (hr : r%2 = 0) (hs : s%2 = 1) (hn : ¬ ∃ t, w.band ha t)
    (i : ℤ) : w.gap i % 2 = 0 := by
  by_cases hi : w.jump i
  · have his : w.jump (i+s) := by unfold jump; rw [w.gap_shift]; exact hi
    have h := (w.no_band_parity ha hn hi his (by have := w.hs; omega)).2
    rw [w.periodic,show i+s-i=s by omega] at h
    have he : s*w.gap i = 2*((s/2)*w.gap i)+w.gap i := by
      calc
        _ = (2*(s/2)+1)*w.gap i := by
          exact congrArg (fun z => z*w.gap i) (show s = 2*(s/2)+1 by omega)
        _ = _ := by ring
    omega
  · have := w.gap_bounds i
    unfold jump at hi
    omega


/-- The seed deficit is measured in units of one missing type.
If it is positive, both letters acquire a bonus band. -/
theorem covers_deficit (ho : a%2 = 1) (ho' : b%2 = 1)
    (hr : r%2 = 1) (hs : s%2 = 0)
    (budget : (r+s-1)/2 - w.N ≤ a/2 + b/2) :
    (a*r+b*s-1)/2 ≤ (w.both a b ha hb).N := by
  have hadd := w.additive ha hb ho ho'
  unfold vertical at hadd
  rw [swap_N] at hadd
  have hx := w.strict_growth ha hr hs
  have hodd := product_odd hr ho
  have heven : (b*s)%2 = 0 := by rw [Int.mul_emod,hs,mul_zero]; decide
  by_cases h : ∃ t, w.swap.band hb t
  · obtain ⟨t,ht⟩ := h
    have hy := w.swap.band_growth hb ht
    rw [swap_N] at hy
    omega
  · have hbase := w.swap.even_runs (w.swap.gaps_no_band hb hs hr h)
    have hy := w.swap.weak_growth hb
    rw [swap_N] at hbase hy
    omega

/-- The combined budget may be split freely over the two letters. -/
theorem both_endpoint (ho : a%2 = 1) (ho' : b%2 = 1)
    (hr : r%2 = 1) (hs : s%2 = 0) (bound : min (r+1) (s+2) ≤ a+b) :
    (a*r+b*s-1)/2 ≤ (w.both a b ha hb).N := by
  apply w.covers_deficit ha hb ho ho' hr hs
  have := w.baseline
  omega


/-! ## Components of the incidence graph

An edge is a type (including zero). Adjacency means the two types have
a coordinate in common. Reachability of edges describes the components
of the ordinary incidence graph because both projections are full.
-/

abbrev Point := ℤ × ℤ

def nearEdge (a b : ℤ) (p : Point) : Point := (nearest a p.1,nearest b p.2)
def liftEdge (a b : ℤ) (p : Point) : Point := (a*p.1,b*p.2)

def adjacent (P : Finset Point) (p q : Point) : Prop :=
  p ∈ P ∧ q ∈ P ∧ (p.1 = q.1 ∨ p.2 = q.2)

def linked (P : Finset Point) : Point → Point → Prop :=
  Relation.ReflTransGen (adjacent P)

lemma linked_map {P Q : Finset Point} {p q : Point}
    (h : linked P p q) (f g : ℤ → ℤ)
    (hf : ∀ z ∈ P, (f z.1,g z.2) ∈ Q) :
    linked Q (f p.1,g p.2) (f q.1,g q.2) := by
  unfold linked at *
  induction h with
  | refl => exact .refl
  | tail h e ih =>
    exact ih.tail ⟨hf _ e.1,hf _ e.2.1,e.2.2.imp (congrArg f) (congrArg g)⟩

lemma lifted {p : Point} (hp : p ∈ w.pairs) :
    liftEdge a b p ∈ (w.both a b ha hb).pairs := by
  exact (w.both_y ha hb _ _).mpr ((w.exact_multiple ha _ _).mpr hp)

lemma rounded {p : Point} (ho : a%2 = 1) (ho' : b%2 = 1)
    (hp : p ∈ (w.both a b ha hb).pairs) :
    nearEdge a b p ∈ w.pairs :=
  w.both_retract ha hb ho ho' hp

include ha in
lemma near_exact (x : ℤ) (hx : a ∣ x) : a*nearest a x = x := by
  obtain ⟨u,rfl⟩ := hx
  unfold nearest
  rw [Int.mul_emod_right,Int.mul_ediv_cancel_left _ ha.ne',
    ite_eq_left (by omega : 2*(0 : ℤ) < a),add_zero]

include ha hb in
lemma near_lift (p : Point) : nearEdge a b (liftEdge a b p) = p := by
  apply Prod.ext
  · exact mul_left_cancel₀ ha.ne' (near_exact ha (a*p.1) (dvd_mul_right _ _))
  · exact mul_left_cancel₀ hb.ne' (near_exact hb (b*p.2) (dvd_mul_right _ _))

lemma incident (ho : a%2 = 1) (ho' : b%2 = 1) {p : Point}
    (hp : p ∈ (w.both a b ha hb).pairs) :
    adjacent (w.both a b ha hb).pairs p (liftEdge a b (nearEdge a b p)) := by
  refine ⟨hp,w.lifted ha hb (w.rounded ha hb ho ho' hp),?_⟩
  exact (w.grid ha hb ho ho' hp).imp
    (fun h => (near_exact ha _ h).symm) (fun h => (near_exact hb _ h).symm)

/-- Two augmented types of the enlarged word lie in the same component
exactly when their nearest-integer projections do in the original word. -/
theorem linked_iff (ho : a%2 = 1) (ho' : b%2 = 1) {p q : Point}
    (hp : p ∈ (w.both a b ha hb).pairs) (hq : q ∈ (w.both a b ha hb).pairs) :
    linked (w.both a b ha hb).pairs p q ↔ linked w.pairs (nearEdge a b p) (nearEdge a b q) := by
  constructor
  · intro h
    exact linked_map h (nearest a) (nearest b) (fun _ hz => w.rounded ha hb ho ho' hz)
  · intro h
    have h' : linked (w.both a b ha hb).pairs (liftEdge a b (nearEdge a b p))
        (liftEdge a b (nearEdge a b q)) :=
      linked_map h (a*·) (b*·) (fun _ hz => w.lifted ha hb hz)
    have eq := w.incident ha hb ho ho' hq
    unfold linked at *
    exact (h'.head (w.incident ha hb ho ho' hp)).tail
      ⟨eq.2.1,hq,eq.2.2.imp Eq.symm Eq.symm⟩

#print axioms common_column
#print axioms both_retract
#print axioms grid_two
#print axioms grid
#print axioms one_axis
#print axioms additive
#print axioms both_affine
#print axioms even_runs
#print axioms covers_deficit
#print axioms both_endpoint
#print axioms linked_iff


end Circle
end BinaryCircle
