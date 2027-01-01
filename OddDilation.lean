import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd dilations of binary circles

Encode a nonconstant binary circle by its periodic path. Horizontal edges are
ones and vertical edges are zeros. The j-th vertical edge is at x-coordinate
X j. The number of ones in its preceding run is X j - X (j-1), possibly 0.
Thus all the data are the successive nonnegative gap lengths, with positive
sum r over s consecutive gaps. Every such sequence describes a circular word.
-/

namespace BinaryCircle

open Finset

structure Circle (r s : ℤ) where
  X : ℤ → ℤ
  mono : Monotone X
  periodic : ∀ i, X (i + s) = X i + r
  hr : 0 < r
  hs : 0 < s

namespace Circle

variable {r s : ℤ} (w : Circle r s)

/-- All integer vertices on row j. -/
def vertex (x j : ℤ) : Prop := w.X (j - 1) ≤ x ∧ x ≤ w.X j

/-- Two consecutive factors on the bi-infinite word with equal letter counts.
The time of a vertex (x,j) is x+j. -/
def step (u v : ℤ) : Prop :=
  ∃ x y : ℤ, w.vertex x y ∧ w.vertex (x + u) (y + v) ∧
    w.vertex (x + 2*u) (y + 2*v)

/-- Distinct half-Parikh pairs whose doubles fit in one circuit, including zero.
For a step with nonnegative coordinates a traversal of at most r+s edges
is equivalent to using at most r ones and at most s zeros. -/
noncomputable def pairs : Finset (ℤ × ℤ) := by
  classical
  exact ((Icc 0 (r/2)) ×ˢ (Icc 0 (s/2))).filter fun p => w.step p.1 p.2

/-- Number of different nonempty square types. -/
noncomputable def N : ℤ := (w.pairs.card : ℤ) - 1

lemma mem_pairs (u v : ℤ) :
    (u,v) ∈ w.pairs ↔ 0 ≤ u ∧ 2*u ≤ r ∧ 0 ≤ v ∧ 2*v ≤ s ∧ w.step u v := by
  classical
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hu,bu⟩,hv,bv⟩,h⟩
    exact ⟨hu,by omega,hv,by omega,h⟩
  · rintro ⟨hu,bu,hv,bv,h⟩
    exact ⟨⟨⟨hu,by omega⟩,hv,by omega⟩,h⟩

lemma zero_mem : (0,0) ∈ w.pairs := by
  have := w.hr
  have := w.hs
  have h : w.vertex (w.X 0) 0 := ⟨w.mono (by omega), le_rfl⟩
  rw [mem_pairs]
  refine ⟨by omega, by omega, by omega, by omega, w.X 0, 0, h, ?_, ?_⟩ <;>
    simpa using h

lemma vertex_shift {x y : ℤ} (h : w.vertex x y) : w.vertex (x+r) (y+s) := by
  unfold vertex at *
  rw [show y+s-1 = (y-1)+s by omega, w.periodic, w.periodic]
  omega

lemma vertex_order {x y x' y' : ℤ} (h : w.vertex x y) (k : w.vertex x' y')
    (h' : y < y') : x ≤ x' :=
  h.2.trans ((w.mono (show y ≤ y'-1 by omega)).trans k.1)

lemma vertex_time {x y x' y' : ℤ} (h : w.vertex x y) (k : w.vertex x' y')
    (h' : x+y ≤ x'+y') : x ≤ x' ∧ y ≤ y' := by
  rcases lt_trichotomy y y' with hlt | he | hgt
  · have := w.vertex_order h k hlt
    omega
  · omega
  · have := w.vertex_order k h hgt
    omega

/-- Equivalence to the usual half-length bound, using one vertex per time. -/
theorem mem_iff_half_length (u v : ℤ) :
    (u,v) ∈ w.pairs ↔ 0 ≤ u ∧ 0 ≤ v ∧ 2*(u+v) ≤ r+s ∧ w.step u v := by
  rw [mem_pairs]
  constructor
  · rintro ⟨hu,bu,hv,bv,h⟩
    exact ⟨hu,hv,by omega,h⟩
  · rintro ⟨hu,hv,hl,hstep⟩
    obtain ⟨x,y,h,g,k⟩ := hstep
    have := w.vertex_time k (w.vertex_shift h) (by omega)
    exact ⟨hu,by omega,hv,by omega,⟨x,y,h,g,k⟩⟩

/-! ## Passing from rows to columns -/

lemma periodic_mul (i n : ℤ) : w.X (i+n*s) = w.X i+n*r := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_mul, one_mul, ← add_assoc, w.periodic, ih, add_mul, one_mul]
    omega
  | pred n ih =>
    have h := w.periodic (i + (-(n : ℤ) - 1)*s)
    rw [sub_mul, one_mul, show i + (-(n : ℤ)*s - s) + s = i + -(n : ℤ)*s by omega,
      ih] at h
    rw [sub_mul, one_mul, sub_mul, one_mul]
    omega

lemma first_above (x : ℤ) :
    ∃ j, x < w.X j ∧ ∀ i, x < w.X i → j ≤ i := by
  have hr := w.hr
  have up (n : ℤ) (hn : 0 ≤ n) : w.X 0+n ≤ w.X (0+n*s) := by
    rw [w.periodic_mul]
    nlinarith
  have dn (n : ℤ) (hn : 0 ≤ n) : w.X (0+(-n)*s) ≤ w.X 0-n := by
    rw [w.periodic_mul]
    nlinarith
  apply Int.exists_least_of_bdd
  · let m := max (w.X 0 - x) 0
    have hm : 0 ≤ m ∧ w.X 0 - x ≤ m := by unfold m; omega
    refine ⟨0+(-m)*s,fun i hi => ?_⟩
    by_contra! h
    have := (w.mono h.le).trans (dn m hm.1)
    omega
  · let m := max (x - w.X 0 + 1) 0
    have hm : 0 ≤ m ∧ x - w.X 0 + 1 ≤ m := by unfold m; omega
    exact ⟨0+m*s, lt_of_lt_of_le (by omega) (up m hm.1)⟩

noncomputable def Y (x : ℤ) : ℤ := (w.first_above x).choose

lemma Y_le_iff (x j : ℤ) : w.Y x ≤ j ↔ x < w.X j := by
  obtain ⟨h,h'⟩ := (w.first_above x).choose_spec
  exact ⟨fun hj => lt_of_lt_of_le h (w.mono hj), h' j⟩

lemma Y_periodic (x : ℤ) : w.Y (x+r) = w.Y x+s := by
  have h (j : ℤ) : w.Y (x+r) ≤ j+s ↔ w.Y x ≤ j := by
    rw [w.Y_le_iff, w.Y_le_iff, w.periodic]
    omega
  have := h (w.Y x)
  have := h (w.Y (x+r) - s)
  omega

noncomputable def swap : Circle s r where
  X := w.Y
  mono := by
    intro x x' h
    exact (w.Y_le_iff x _).2 (lt_of_le_of_lt h ((w.Y_le_iff x' _).1 le_rfl))
  periodic := w.Y_periodic
  hr := w.hs
  hs := w.hr

lemma swap_vertex (x y : ℤ) : w.swap.vertex y x ↔ w.vertex x y := by
  change w.Y (x-1) ≤ y ∧ y ≤ w.Y x ↔ w.X (y-1) ≤ x ∧ x ≤ w.X y
  have := w.Y_le_iff (x-1) y
  have := w.Y_le_iff x (y-1)
  omega

lemma swap_step (u v : ℤ) : w.swap.step v u ↔ w.step u v := by
  simp only [step, swap_vertex]
  exact ⟨fun ⟨x,y,h⟩ => ⟨y,x,h⟩, fun ⟨x,y,h⟩ => ⟨y,x,h⟩⟩

lemma swap_mem (u v : ℤ) : (v,u) ∈ w.swap.pairs ↔ (u,v) ∈ w.pairs := by
  rw [mem_pairs, mem_pairs, swap_step]
  exact ⟨fun ⟨a,b,c,d,h⟩ => ⟨c,d,a,b,h⟩, fun ⟨a,b,c,d,h⟩ => ⟨c,d,a,b,h⟩⟩


/-! ## Each allowed count of one letter occurs

This is the column argument of Bhattacharjee, adapted to the closed rectangle.
We take a minimum of the gap sum D. Its difference D(i+v)-D(i) is nonpositive
v rows earlier and nonnegative at the minimum. An upward crossing in between
gives the three vertices. At exactly a half-period one may have to reverse.
-/

lemma crossing (v : ℤ) (hv : 0 < v) :
    ∃ i : ℤ,
      w.X (i-1) + w.X (i+2*v-1) ≤ 2*w.X (i+v-1) ∧
      2*w.X (i+v) ≤ w.X i + w.X (i+2*v) := by
  let D := fun i : ℤ => w.X (i+v) - w.X i
  have lower : ∀ i : ℤ, 0 ≤ D i := by
    intro i
    exact sub_nonneg.mpr (w.mono (by omega))
  obtain ⟨_, ⟨j,rfl⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun u => ∃ i, D i = u)
    ⟨0, fun _ ⟨i,hi⟩ => hi ▸ lower i⟩ ⟨D 0, 0, rfl⟩
  have h (i : ℤ) : D j ≤ D i := hmin _ ⟨i,rfl⟩
  obtain ⟨l, ⟨hl,hprev⟩, hmax⟩ :=
    Int.exists_greatest_of_bdd (P := fun l => l < j ∧ D (l+v) ≤ D l)
      ⟨j,fun _ hz => hz.1.le⟩
      ⟨j-v,by omega,by rw [sub_add_cancel]; exact h _⟩
  have hnext : D (l+1) ≤ D (l+1+v) := by
    by_cases he : l+1 = j
    · rw [he]
      exact h _
    · by_contra! hbad
      have := hmax (l+1) ⟨by omega,hbad.le⟩
      omega
  unfold D at hprev hnext
  refine ⟨l+1, ?_, ?_⟩
  · rw [show l+1-1=l by omega, show l+1+2*v-1 = l+v+v by omega,
      show l+1+v-1 = l+v by omega]
    omega
  · rw [show l+1+2*v = l+1+v+v by omega]
    omega

lemma complement {u v : ℤ} (h : w.step u v) : w.step (r-u) (s-v) := by
  obtain ⟨x,y,h₀,h₁,h₂⟩ := h
  refine ⟨x+2*u,y+2*v,h₂, ?_, ?_⟩
  · rw [show x+2*u+(r-u)=x+u+r by omega, show y+2*v+(s-v)=y+v+s by omega]
    exact w.vertex_shift h₁
  · rw [show x+2*u+2*(r-u)=x+r+r by omega, show y+2*v+2*(s-v)=y+s+s by omega]
    exact w.vertex_shift (w.vertex_shift h₀)

theorem row (v : ℤ) (hv : 0 ≤ v) (bv : 2*v ≤ s) : ∃ u, (u,v) ∈ w.pairs := by
  have hr := w.hr
  rcases hv.eq_or_lt with he | hv
  · subst v
    exact ⟨0,w.zero_mem⟩
  obtain ⟨i,hlo,hhi⟩ := w.crossing v hv
  let c := w.X (i+v)
  let u := max (c - w.X i) (w.X (i+2*v-1) - c)
  have h₀ : w.X (i-1) ≤ w.X i := w.mono (by omega)
  have h₁ : w.X (i+v-1) ≤ c := w.mono (show i+v-1 ≤ i+v by omega)
  have h₂ : w.X (i+2*v-1) ≤ w.X (i+2*v) := w.mono (by omega)
  have h₃ : w.X i ≤ c := w.mono (show i ≤ i+v by omega)
  have h₄ : c ≤ w.X (i+2*v-1) := w.mono (show i+v ≤ i+2*v-1 by omega)
  have hl : w.vertex (c-u) i := by unfold vertex u c at *; omega
  have hm : w.vertex (c-u+u) (i+v) := by rw [sub_add_cancel]; exact ⟨h₁,le_rfl⟩
  have ht : w.vertex (c-u+2*u) (i+2*v) := by unfold vertex u c at *; omega
  have hu : 0 ≤ u := by unfold u; omega
  have bu : u ≤ r := by
    have := w.vertex_order hm (w.vertex_shift hl) (by omega)
    omega
  have step' : w.step u v := ⟨c-u,i,hl,hm,ht⟩
  by_cases h : 2*u ≤ r
  · exact ⟨u,(w.mem_pairs u v).mpr ⟨hu,h,hv.le,bv,step'⟩⟩
  have he : s-v = v := by
    by_contra he
    have := w.vertex_order ht (w.vertex_shift hl) (by omega)
    omega
  have hc := w.complement step'
  rw [he] at hc
  exact ⟨r-u,(w.mem_pairs _ _).mpr ⟨by omega,by omega,hv.le,bv,hc⟩⟩

theorem column (u : ℤ) (hu : 0 ≤ u) (bu : 2*u ≤ r) :
    ∃ v, (u,v) ∈ w.pairs := by
  obtain ⟨v,hv⟩ := w.swap.row u hu bu
  exact ⟨v,(w.swap_mem u v).mp hv⟩

lemma col_card (t : ℤ) (ht : 0 ≤ t) :
    ((Icc 0 (t/2) : Finset ℤ).card : ℤ) = t/2 + 1 := by
  rw [Int.card_Icc]
  omega

theorem baseline : max (r/2) (s/2) ≤ w.N := by
  have hr := w.hr
  have hs := w.hs
  have hrow : (Icc 0 (s/2) : Finset ℤ).card ≤ w.pairs.card := by
    apply card_le_card_of_surjOn Prod.snd
    intro v hv
    obtain ⟨hv,bv⟩ := mem_Icc.mp hv
    obtain ⟨u,h⟩ := w.row v hv (by omega)
    exact ⟨(u,v),h,rfl⟩
  have hcol : (Icc 0 (r/2) : Finset ℤ).card ≤ w.pairs.card := by
    apply card_le_card_of_surjOn Prod.fst
    intro u hu
    obtain ⟨hu,bu⟩ := mem_Icc.mp hu
    obtain ⟨v,h⟩ := w.column u hu (by omega)
    exact ⟨(u,v),h,rfl⟩
  have := col_card r hr.le
  have := col_card s hs.le
  unfold N
  omega


/-! ## Separating inherited columns, fresh columns and extra types -/

/-- Replace each horizontal edge by a consecutive block of a edges. -/
def stretch (a : ℤ) (ha : 0 < a) : Circle (a*r) s where
  X := fun j => a*w.X j
  mono := fun _ _ h => mul_le_mul_of_nonneg_left (w.mono h) ha.le
  periodic := fun j => by rw [w.periodic, mul_add]
  hr := mul_pos ha w.hr
  hs := w.hs

variable {a : ℤ} (ha : 0 < a)

lemma stretch_vertex {x y : ℤ} (h : w.vertex x y) :
    (w.stretch a ha).vertex (a*x) y :=
  ⟨mul_le_mul_of_nonneg_left h.1 ha.le, mul_le_mul_of_nonneg_left h.2 ha.le⟩

lemma stretch_mem {u v : ℤ} (h : (u,v) ∈ w.pairs) :
    (a*u,v) ∈ (w.stretch a ha).pairs := by
  obtain ⟨hu,bu,hv,bv,x,y,h₀,h₁,h₂⟩ := (w.mem_pairs _ _).mp h
  rw [mem_pairs]
  refine ⟨mul_nonneg ha.le hu, ?_,hv,bv,a*x,y,w.stretch_vertex ha h₀,?_,?_⟩
  · rw [show 2*(a*u) = a*(2*u) by ring]
    exact mul_le_mul_of_nonneg_left bu ha.le
  · rw [← mul_add]
    exact w.stretch_vertex ha h₁
  · rw [show a*x+2*(a*u) = a*(x+2*u) by ring]
    exact w.stretch_vertex ha h₂

/-- A pure-horizontal type that can be set aside without losing its column. -/
def extra (x : ℤ) : Prop :=
  (x,0) ∈ w.pairs ∧ ∃ y : ℤ, 0 < y ∧ (x,y) ∈ w.pairs

/-- The projection argument works with any set B of fresh columns in
which both a pure type and a mixed type occur. -/
theorem growth (B : Finset ℤ)
    (hb : ∀ x ∈ B, ¬ a ∣ x ∧ (w.stretch a ha).extra x) :
    w.N + (a*r)/2 - r/2 + B.card ≤ (w.stretch a ha).N := by
  let w' := w.stretch a ha
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (a*p.1,p.2)
  let g : ℤ → ℤ × ℤ := fun x => (x,0)
  let A := w.pairs.image f
  let E := B.image g
  have hA : A ⊆ w'.pairs := by
    apply image_subset_iff.mpr
    rintro ⟨u,v⟩ h
    exact w.stretch_mem ha h
  have hE : E ⊆ w'.pairs := by
    apply image_subset_iff.mpr
    exact fun x h => (hb x h).2.1
  have hAc : A.card = w.pairs.card := by
    apply card_image_iff.mpr
    rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ ha.ne' h.1) h.2
  have hEc : E.card = B.card := by
    apply card_image_iff.mpr
    exact fun _ _ _ _ h => congrArg Prod.fst h
  have hAE : Disjoint A E := by
    apply disjoint_left.mpr
    intro p hp he
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hp
    obtain ⟨x,hx,h⟩ := mem_image.mp he
    have heq : x = a*u := congrArg Prod.fst h
    exact (hb x hx).1 ⟨u,heq⟩
  let D := (Icc 0 (r/2)).image (fun u => a*u)
  let C := Icc 0 (a*r/2)
  have hd : D ⊆ C := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨hx,bx⟩ := mem_Icc.mp hx
    have hu := mul_le_mul_of_nonneg_left (show 2*x ≤ r by omega) ha.le
    rw [show a*(2*x) = 2*(a*x) by ring] at hu
    exact mem_Icc.mpr ⟨mul_nonneg ha.le hx,by omega⟩
  have hdc : D.card ≤ (Icc 0 (r/2) : Finset ℤ).card := card_image_le
  have cover : (C \ D).card ≤ (w'.pairs \ (A ∪ E)).card := by
    apply card_le_card_of_surjOn Prod.fst
    intro x hx
    obtain ⟨hx,nd⟩ := mem_sdiff.mp hx
    have na (y : ℤ) : (x,y) ∉ A := by
      intro h
      obtain ⟨⟨u,v⟩,h,hf⟩ := mem_image.mp h
      obtain ⟨hu,bu,_⟩ := (w.mem_pairs _ _).mp h
      exact nd (mem_image.mpr ⟨u,mem_Icc.mpr ⟨hu,by omega⟩,congrArg Prod.fst hf⟩)
    by_cases h : x ∈ B
    · obtain ⟨y,hy,py⟩ := (hb x h).2.2
      refine ⟨(x,y),mem_sdiff.mpr ⟨py, ?_⟩,rfl⟩
      intro hm
      rcases mem_union.mp hm with hA' | hE'
      · exact na y hA'
      · obtain ⟨z,_,heq⟩ := mem_image.mp hE'
        have : (0 : ℤ) = y := congrArg Prod.snd heq
        omega
    · obtain ⟨hx,bx⟩ := mem_Icc.mp hx
      obtain ⟨y,py⟩ := w'.column x hx (by omega)
      refine ⟨(x,y),mem_sdiff.mpr ⟨py, ?_⟩,rfl⟩
      intro hm
      rcases mem_union.mp hm with hA' | hE'
      · exact na y hA'
      · obtain ⟨z,hz,heq⟩ := mem_image.mp hE'
        have : z = x := congrArg Prod.fst heq
        exact h (this ▸ hz)
  have h1 := card_sdiff_add_card_eq_card hd
  have h2 := card_sdiff_add_card_eq_card (union_subset hA hE)
  have h3 := card_union_of_disjoint hAE
  have h4 : (C.card : ℤ) = a*r/2 + 1 := col_card _ (mul_pos ha w.hr).le
  have h5 := col_card r w.hr.le
  change w.N + (a*r)/2 - r/2 + B.card ≤ w'.N
  unfold N
  omega

theorem weak_growth : w.N + (a*r)/2 - r/2 ≤ (w.stretch a ha).N := by
  simpa using w.growth ha ∅ (by simp)


/-! ## Finding an interval of fresh columns with a second type -/

/-- Length of the horizontal run just before vertical edge i. -/
def gap (i : ℤ) : ℤ := w.X i - w.X (i-1)

def jump (i : ℤ) : Prop := 0 < w.gap i

/-- Consecutive positive horizontal runs. The intervening vertical run
has length j-i and constant x-coordinate X i. -/
def next (i j : ℤ) : Prop :=
  w.jump i ∧ w.jump j ∧ i < j ∧ w.X i = w.X (j-1)

lemma gap_bounds (i : ℤ) : 0 ≤ w.gap i ∧ w.gap i ≤ r := by
  have hs := w.hs
  have h₁ : w.X (i-1) ≤ w.X i := w.mono (by omega)
  have h₂ : w.X i ≤ w.X (i-1+s) := w.mono (by omega)
  rw [w.periodic] at h₂
  unfold gap
  omega

lemma gap_shift (i : ℤ) : w.gap (i+s) = w.gap i := by
  unfold gap
  rw [show i+s-1 = i-1+s by omega, w.periodic, w.periodic]
  omega

lemma next_short {i j : ℤ} (h : w.next i j) : j ≤ i+s := by
  have hr := w.hr
  by_contra! h'
  have hh := w.mono (show i+s ≤ j-1 by omega)
  rw [w.periodic, ← h.2.2.2] at hh
  omega

lemma next_flat {i j : ℤ} (h : w.next i j) (l : ℤ) (hl : i ≤ l) (bl : l < j) :
    w.X l = w.X i := by
  have h₁ := w.mono hl
  have h₂ := w.mono (show l ≤ j-1 by omega)
  rw [← h.2.2.2] at h₂
  omega

lemma next_prev {i j : ℤ} (h : w.next i j) {k : ℤ} (hk : w.jump k) (bk : k < j) :
    k ≤ i := by
  by_contra! hc
  have h₁ := w.next_flat h k hc.le bk
  have h₂ := w.next_flat h (k-1) (by omega) (by omega)
  unfold jump gap at hk
  omega

lemma jump_after (i : ℤ) :
    ∃ j, w.jump j ∧ i < j ∧ w.X i = w.X (j-1) := by
  have hr := w.hr
  obtain ⟨j,hj,hmin⟩ := Int.exists_least_of_bdd (P := fun l => w.X i < w.X l)
    ⟨i,fun l h => le_of_not_gt (fun hl => (w.mono hl.le).not_gt h)⟩
    ⟨i+s,by rw [w.periodic]; omega⟩
  have hi : i < j := lt_of_not_ge (fun h => (w.mono h).not_gt hj)
  have he : w.X i = w.X (j-1) := by
    apply le_antisymm (w.mono (by omega))
    by_contra! h
    have := hmin (j-1) h
    omega
  refine ⟨j,?_,hi,he⟩
  unfold jump gap
  omega

lemma jump_before {j : ℤ} (hj : w.jump j) : ∃ i, w.next i j := by
  have hr := w.hr
  obtain ⟨i,hi,hmin⟩ := Int.exists_least_of_bdd (P := fun l => w.X (j-1) ≤ w.X l)
    ⟨j-1-s, fun l h => by
      by_contra! hc
      have := w.mono (show l+s ≤ j-1 by omega)
      rw [w.periodic] at this
      omega⟩
    ⟨j-1, le_rfl⟩
  have hb := hmin (j-1) le_rfl
  have he := w.mono hb
  have hd : w.X (i-1) < w.X (j-1) := by
    by_contra! h
    have := hmin (i-1) h
    omega
  refine ⟨i,?_,hj,by omega,by omega⟩
  unfold jump gap
  omega

lemma through_flat {i j : ℤ} (h : w.next i j) {y : ℤ} (hy : i ≤ y) (by' : y ≤ j) :
    w.vertex (w.X i) y := by
  have hl := w.mono (show y-1 ≤ j-1 by omega)
  rw [← h.2.2.2] at hl
  exact ⟨hl,w.mono hy⟩

lemma pure {i x : ℤ} (hx : 0 ≤ x) (bx : 2*x ≤ a*w.gap i) :
    (x,0) ∈ (w.stretch a ha).pairs := by
  have h := mul_le_mul_of_nonneg_left (w.gap_bounds i).2 ha.le
  have hs := w.hs
  have bxr := bx.trans h
  unfold gap at bx
  rw [mul_sub] at bx
  rw [mem_pairs]
  refine ⟨hx,by omega,le_refl _,by omega,a*w.X (i-1),i,?_,?_,?_⟩ <;>
    simp only [vertex,stretch, mul_zero,add_zero] <;> omega

/-- An open interval in the doubled horizontal coordinate on which x gives
at least two types. Endpoints are consecutive multiples of a. -/
def band (h : ℤ) : Prop :=
  ∀ x : ℤ, a*h < 2*x → 2*x < a*(h+1) → (w.stretch a ha).extra x

lemma even_band {i j : ℤ} (h : w.next i j) (he : (j-i)%2 = 0) :
    w.band ha 0 := by
  intro x hl hu
  have hi := h.1
  have hj := h.2.1
  have hij := h.2.2.1
  have hflat := h.2.2.2
  have hshort := w.next_short h
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ w.gap i from hi) ha.le
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ w.gap j from hj) ha.le
  simp only [mul_zero,zero_add,mul_one] at hl hu h₁ h₂
  have hpure := w.pure ha (i := i) (x := x) (by omega) (by omega)
  have hbound := ((w.stretch a ha).mem_pairs x 0).mp hpure
  let y := (j-i)/2
  have hy : 0 < y ∧ 2*y = j-i := by unfold y; omega
  refine ⟨hpure, y,hy.1, ?_⟩
  rw [mem_pairs]
  refine ⟨hbound.1,hbound.2.1,hy.1.le,by omega,a*w.X i-x,i,?_,?_,?_⟩
  · unfold gap at h₁
    rw [mul_sub] at h₁
    change a*w.X (i-1) ≤ a*w.X i-x ∧ a*w.X i-x ≤ a*w.X i
    omega
  · rw [sub_add_cancel]
    exact w.stretch_vertex ha (w.through_flat h (by omega) (by omega))
  · rw [show i+2*y=j by omega]
    unfold gap at h₂
    rw [mul_sub, ← hflat] at h₂
    change a*w.X (j-1) ≤ _ ∧ _ ≤ a*w.X j
    rw [← hflat]
    omega


/-- A shorter positive horizontal run between two vertical runs. Take
the smaller of the vertical lengths as the second coordinate, extend
the endpoint on the shorter side outwards and keep the centre on the
horizontal run. The longer horizontal run gives a pure type as well. -/
lemma shorter_band {i j k t : ℤ} (h : w.next i j) (g : w.next j k)
    (hk : k ≤ i+s) (hd : w.gap j < w.gap t) :
    w.band ha (w.gap j) := by
  intro x hl hu
  have hi := h.1
  have hj := h.2.1
  have hm := g.2.1
  have hij := h.2.2.1
  have hjk := g.2.2.1
  have hflat := h.2.2.2
  have gflat := g.2.2.2
  have h₀ := mul_le_mul_of_nonneg_left (show 1 ≤ w.gap i from hi) ha.le
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ w.gap j from hj) ha.le
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ w.gap k from hm) ha.le
  have h₃ := mul_le_mul_of_nonneg_left (show w.gap j+1 ≤ w.gap t by omega) ha.le
  have hpure := w.pure ha (i := t) (x := x) (by omega) (by omega)
  have hb := ((w.stretch a ha).mem_pairs x 0).mp hpure
  unfold gap at h₀ h₁ h₂ hl hu
  simp only [mul_one,mul_add,mul_sub,← hflat,← gflat] at h₀ h₁ h₂ hl hu
  have hh : a*w.X i ≤ a*w.X j := by omega
  rcases le_total (j-i) (k-j) with hleft | hright
  · refine ⟨hpure,j-i,by omega,?_⟩
    rw [mem_pairs]
    refine ⟨hb.1,hb.2.1,by omega,by omega,a*w.X j-2*x,i,?_,?_,?_⟩
    · change a*w.X (i-1) ≤ _ ∧ _ ≤ a*w.X i
      omega
    · rw [show i+(j-i) = j by omega]
      change a*w.X (j-1) ≤ _ ∧ _ ≤ a*w.X j
      rw [← hflat]
      omega
    · rw [sub_add_cancel]
      exact w.stretch_vertex ha (w.through_flat g (by omega) (by omega))
  · refine ⟨hpure,k-j,by omega,?_⟩
    rw [mem_pairs]
    refine ⟨hb.1,hb.2.1,by omega,by omega,a*w.X i,j-(k-j),?_,?_,?_⟩
    · exact w.stretch_vertex ha (w.through_flat h (by omega) (by omega))
    · rw [sub_add_cancel]
      change a*w.X (j-1) ≤ _ ∧ _ ≤ a*w.X j
      rw [← hflat]
      omega
    · rw [show j-(k-j)+2*(k-j) = k by omega]
      change a*w.X (k-1) ≤ _ ∧ _ ≤ a*w.X k
      rw [← gflat]
      omega


lemma no_band_next (hn : ¬ ∃ t, w.band ha t) {i j : ℤ} (h : w.next i j) :
    w.gap i = w.gap j ∧ (j-i)%2 = 1 := by
  have hij := w.next_short h
  have hne : w.gap i ≠ w.gap j → j < i+s := by
    intro hd
    by_contra! he
    have : j = i+s := by omega
    exact hd (this ▸ (w.gap_shift i).symm)
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy (w.gap i) (w.gap j) with hl | he | hg
    · obtain ⟨p,hp⟩ := w.jump_before h.1
      have hj : w.jump (j-s) := by
        have hf := w.gap_shift (j-s)
        rw [sub_add_cancel] at hf
        unfold jump
        rw [← hf]
        exact h.2.1
      have hji := hne hl.ne
      have := w.next_prev hp hj (by omega)
      exact (hn ⟨_,w.shorter_band ha hp h (by omega) hl⟩).elim
    · exact he
    · obtain ⟨k,hk,hjk,hf⟩ := w.jump_after j
      have g : w.next j k := ⟨h.2.1,hk,hjk,hf⟩
      have hi : w.jump (i+s) := by unfold jump; rw [w.gap_shift]; exact h.1
      have hji := hne hg.ne'
      have hki : k ≤ i+s := by
        by_contra! hbad
        have := w.next_prev g hi hbad
        omega
      exact (hn ⟨_,w.shorter_band ha h g hki hg⟩).elim
  · by_contra h'
    exact hn ⟨0,w.even_band ha h (by omega)⟩

/-- In the absence of such an interval, all nonempty horizontal runs
have the same length, and successive vertical runs have odd length.
At every positive run the parity of X thus tracks a fixed multiple
of the row index. -/
lemma no_band_parity (hn : ¬ ∃ t, w.band ha t)
    {i j : ℤ} (hi : w.jump i) (hj : w.jump j) (hij : i ≤ j) :
    w.gap i = w.gap j ∧
      (w.X j - w.X i - (j-i)*w.gap i)%2 = 0 := by
  let P := fun l : ℤ => w.gap i = w.gap l ∧
    (w.X l - w.X i - (l-i)*w.gap i)%2 = 0
  change P j
  by_contra hbad
  obtain ⟨l,⟨hl,hjl,hpl⟩,hmin⟩ :=
    Int.exists_least_of_bdd (P := fun t => i ≤ t ∧ w.jump t ∧ ¬ P t)
      ⟨i,fun _ h => h.1⟩ ⟨j,hij,hj,hbad⟩
  have hne : i < l := by
    rcases hl.eq_or_lt with he | h
    · subst l
      exact (hpl (by simp [P])).elim
    · exact h
  obtain ⟨p,hp⟩ := w.jump_before hjl
  have hip := w.next_prev hp hi hne
  have hpl' := hp.2.2.1
  have hprev : P p := by
    by_contra h
    have := hmin p ⟨hip,hp.1,h⟩
    omega
  obtain ⟨he,hodd⟩ := w.no_band_next ha hn hp
  have eq : w.gap i = w.gap l := hprev.1.trans he
  have hdiff : w.X l - w.X p = w.gap i := by rw [eq, hp.2.2.2]; rfl
  have hmul : (l-p)*w.gap i = 2*((l-p)/2*w.gap i)+w.gap i := by
    calc
      _ = (2*((l-p)/2)+1)*w.gap i := by
        exact congrArg (fun z => z*w.gap i) (show l-p = 2*((l-p)/2)+1 by omega)
      _ = _ := by ring
  have hsum : (l-i)*w.gap i = (l-p)*w.gap i + (p-i)*w.gap i := by ring
  have := hprev.2
  exact hpl ⟨eq,by omega⟩

theorem exists_band (hr : r%2 = 1) (hs : s%2 = 0) : ∃ t, w.band ha t := by
  by_contra hn
  obtain ⟨i,hi,_⟩ := w.jump_after 0
  have his : w.jump (i+s) := by unfold jump; rw [w.gap_shift]; exact hi
  have h := (w.no_band_parity ha hn hi his (by have := w.hs; omega)).2
  rw [w.periodic,show i+s-i=s by omega] at h
  have he : s*w.gap i = 2*((s/2)*w.gap i) := by
    calc
      _ = (2*(s/2))*w.gap i := by
        exact congrArg (fun z => z*w.gap i) (show s = 2*(s/2) by omega)
      _ = _ := by ring
  omega


/-! ## Main theorems -/

/-- The new pure-horizontal pairs cover at least floor((a-1)/2)
fresh columns. -/
theorem band_growth {t : ℤ} (h : w.band ha t) :
    w.N + (a*r)/2 - r/2 + (a-1)/2 ≤ (w.stretch a ha).N := by
  let B := Icc (a*t/2 + 1) ((a*t+a-1)/2)
  have hc : (a-1)/2 ≤ (B.card : ℤ) := by
    unfold B
    rw [Int.card_Icc]
    omega
  have hb : ∀ x ∈ B, ¬ a ∣ x ∧ (w.stretch a ha).extra x := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    have lo : a*t < 2*x := by omega
    have hi : 2*x < a*(t+1) := by rw [mul_add,mul_one]; omega
    refine ⟨?_,h x lo hi⟩
    rintro ⟨u,rfl⟩
    rw [show 2*(a*u) = a*(2*u) by ring] at lo hi
    have := (mul_lt_mul_iff_of_pos_left ha).mp lo
    have := (mul_lt_mul_iff_of_pos_left ha).mp hi
    omega
  have := w.growth ha B hb
  omega

/-- A strict lower bound on the change in the number of distinct
nonempty square types. No endpoint hypothesis on the seed. -/
theorem strict_growth (hr : r%2 = 1) (hs : s%2 = 0) :
    w.N + (a*r)/2 - r/2 + (a-1)/2 ≤ (w.stretch a ha).N := by
  obtain ⟨_,h⟩ := w.exists_band ha hr hs
  exact w.band_growth ha h

lemma product_odd (hr : r%2 = 1) (ho : a%2 = 1) : (a*r)%2 = 1 := by
  rw [Int.mul_emod,hr,ho]
  decide

/-- In particular, an odd expansion improves the endpoint margin
by at least (a-1)/2. -/
theorem odd_growth (ho : a%2 = 1) (hr : r%2 = 1) (hs : s%2 = 0) :
    2*w.N + (a-1)*(r+1) ≤ 2*(w.stretch a ha).N := by
  have := w.strict_growth ha hr hs
  have := product_odd hr ho
  rw [show (a-1)*(r+1) = a*r-r+a-1 by ring]
  omega

/-- Every word in this unbounded family satisfies the inequality
of Bhattacharjee, Conjecture 5.5, unconditionally. -/
theorem endpoint (ho : a%2 = 1) (hr : r%2 = 1) (hs : s%2 = 0)
    (bound : min r (s+1) ≤ a) :
    (a*r+s-1)/2 ≤ (w.stretch a ha).N := by
  have := w.odd_growth ha ho hr hs
  have := w.baseline
  rw [show (a-1)*(r+1) = a*r-r+a-1 by ring] at *
  omega

#print axioms odd_growth
#print axioms endpoint


end Circle
end BinaryCircle
