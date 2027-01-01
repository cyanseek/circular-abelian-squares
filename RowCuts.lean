import SparseGaps

/-!
# A row-intersection criterion for the endpoint inequality

Zeros are horizontal and ones are vertical. The number of vertical
letters s is fixed in the external integer queries. Neither the number
of horizontal letters r nor the individual gap lengths are bounded.
This module verifies the interval test and the counting implications.
It makes no call to an external decision procedure.
-/

namespace BinaryCircle
open Finset
namespace Circle

variable {r s : ℤ} (w : Circle r s)

def first (i k : ℤ) : ℤ :=
  if k = 0 then 0 else
  max (w.X (i+k)-w.X (i+1)) (max (w.X (i+2*k)-w.X (i+k+1))
    ((w.X (i+2*k)-w.X (i+1)+1)/2))

def last (i k : ℤ) : ℤ :=
  if k = 0 then (w.X (i+1)-w.X i)/2 else
  min (r/2) (min (w.X (i+k+1)-w.X i)
    (min (w.X (i+2*k+1)-w.X (i+k)) ((w.X (i+2*k+1)-w.X i)/2)))

def fitsRow (k x : ℤ) : Prop := ∃ i, w.first i k ≤ x ∧ x ≤ w.last i k

lemma gap_i (i : ℤ) : w.X (i+1)-w.X i ≤ r := by
  have hs := w.hs
  have h := w.mono (show i+1 ≤ i+s by omega)
  rw [w.periodic] at h
  omega

lemma row_boxes (l u m v p q x : ℤ) (hl : l ≤ u) (hm : m ≤ v) (hp : p ≤ q) :
    (∃ a, (l ≤ a ∧ a ≤ u) ∧ (m ≤ a+x ∧ a+x ≤ v) ∧
      (p ≤ a+2*x ∧ a+2*x ≤ q)) ↔
      max (m-u) (max (p-v) ((p-u+1)/2)) ≤ x ∧
      x ≤ min (v-l) (min (q-m) ((q-l)/2)) := by
  constructor
  · rintro ⟨a,h⟩
    omega
  · intro h
    exact ⟨max l (max (m-x) (p-2*x)),by omega⟩

lemma interval_step (i k x : ℤ) (hk : 0 ≤ k) :
    (w.first i k ≤ x ∧ x ≤ w.last i k) ↔
    0 ≤ x ∧ 2*x ≤ r ∧
    ∃ a, w.vertex a (i+1) ∧ w.vertex (a+x) (i+1+k) ∧
      w.vertex (a+2*x) (i+1+2*k) := by
  unfold first last vertex
  simp only [show i+1+k=i+k+1 by omega,show i+1+2*k=i+2*k+1 by omega,
    add_sub_cancel_right]
  rcases hk.eq_or_lt with e|h
  · subst k
    rw [ite_eq_left rfl, ite_eq_left rfl]
    simp only [mul_zero,add_zero]
    have := w.gap_i i
    constructor
    · intro h'
      exact ⟨by omega,by omega,w.X i,by omega⟩
    · rintro ⟨_,_,a,h'⟩
      omega
  · rw [ite_eq_right h.ne',ite_eq_right h.ne',row_boxes]
    · have := w.mono (show i+1 ≤ i+k by omega)
      omega
    · exact w.mono (by omega)
    · exact w.mono (by omega)
    · exact w.mono (by omega)

theorem fits_iff (k x : ℤ) (hk : 0 ≤ k) (bk : 2*k ≤ s) :
    w.fitsRow k x ↔ (x,k) ∈ w.pairs := by
  rw [mem_pairs]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨a,b,c,g⟩ := (w.interval_step i k x hk).mp h
    exact ⟨a,b,hk,bk,c,_,g⟩
  · rintro ⟨a,b,_,_,u,j,h⟩
    exact ⟨j-1,(w.interval_step (j-1) k x hk).mpr ⟨a,b,u,by simpa using h⟩⟩

def linkedRows (j k : ℤ) : Prop :=
  ∃ i l, w.first i j ≤ w.last i j ∧ w.first l k ≤ w.last l k ∧
    w.first i j ≤ w.last l k ∧ w.first l k ≤ w.last i j

theorem linked_iff_shared (j k : ℤ) (hj : 0 ≤ j) (bj : 2*j ≤ s)
    (hk : 0 ≤ k) (bk : 2*k ≤ s) :
    w.linkedRows j k ↔ ∃ x, (x,j) ∈ w.pairs ∧ (x,k) ∈ w.pairs := by
  simp only [← w.fits_iff j _ hj bj,← w.fits_iff k _ hk bk]
  constructor
  · rintro ⟨i,l,h⟩
    exact ⟨max (w.first i j) (w.first l k),⟨i,by omega⟩,⟨l,by omega⟩⟩
  · rintro ⟨x,⟨i,h⟩,⟨l,h'⟩⟩
    exact ⟨i,l,by omega⟩


/-! ## One period suffices, and the integer encoding is exact -/

lemma interval_periodic (i k m : ℤ) :
    w.first (i+m*s) k = w.first i k ∧ w.last (i+m*s) k = w.last i k := by
  have h (j : ℤ) : w.X (i+m*s+j) = w.X (i+j)+m*r := by
    rw [show i+m*s+j = i+j+m*s by omega,w.periodic_mul]
  have h' (j : ℤ) : w.X (i+m*s+j+1) = w.X (i+j+1)+m*r := by
    rw [show i+m*s+j+1 = i+j+1+m*s by omega,w.periodic_mul]
  unfold first last
  simp only [h',h,w.periodic_mul,add_sub_add_right_eq_sub,and_self]

theorem finite_row (k x : ℤ) (hk : 0 ≤ k) (bk : 2*k ≤ s) :
    (x,k) ∈ w.pairs ↔ ∃ i, 0 ≤ i ∧ i < s ∧ w.first i k ≤ x ∧ x ≤ w.last i k := by
  rw [← w.fits_iff k x hk bk]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨hl,hu⟩ := w.interval_periodic (i%s) k (i/s)
    rw [mul_comm,Int.emod_add_mul_ediv] at hl hu
    exact ⟨i%s,Int.emod_nonneg _ w.hs.ne',Int.emod_lt_of_pos _ w.hs,
      by rwa [← hl,← hu]⟩
  · rintro ⟨i,_,_,h⟩
    exact ⟨i,h⟩

lemma encode_low (a b c L : ℤ) :
    L = max a (max b ((c+1)/2)) ↔
      L ≥ a ∧ L ≥ b ∧ 2*L ≥ c ∧ (L = a ∨ L = b ∨ 2*L ≤ c+1) := by omega

lemma encode_high (d e f U H : ℤ) :
    H = min U (min d (min e (f/2))) ↔
      H ≤ d ∧ H ≤ e ∧ 2*H ≤ f ∧ H ≤ U ∧ (H = d ∨ H = e ∨ 2*H ≥ f-1 ∨ H = U) := by
  omega

lemma encode_disjoint (a b c d : ℤ) :
    (¬ ∃ x, (a ≤ x ∧ x ≤ b) ∧ (c ≤ x ∧ x ≤ d)) ↔
      a > b ∨ c > d ∨ b < c ∨ a > d := by
  constructor
  · intro h
    by_contra hn
    exact h ⟨max a c,by omega⟩
  · rintro h ⟨x,hx⟩
    omega


/-! ## A redundant constraint for the cut between the two central rows -/

/-- The midpoint of the whole window lies in its middle gap. -/
def centered (i k : ℤ) : Prop :=
  2*w.X (i+k) ≤ w.X i + w.X (i+2*k+1) ∧
    w.X i + w.X (i+2*k+1) ≤ 2*w.X (i+k+1)

lemma centered_link (i k : ℤ) (hk : 0 ≤ k) (bk : 2*(k+1) ≤ s)
    (even : (w.X (i+2*k+1)-w.X i)%2 = 0) (h : w.centered i k) :
    w.linkedRows k (k+1) := by
  let x := (w.X (i+2*k+1)-w.X i)/2
  have h₁ := w.mono (show i ≤ i+2*k+1 by omega)
  have h₂ := w.mono (show i+2*k+1 ≤ i+s by omega)
  rw [w.periodic] at h₂
  have h₃ : w.X i + 2*x = w.X (i+2*k+1) := by unfold x; omega
  have l (j : ℤ) : w.vertex (w.X j) j := ⟨w.mono (by omega),le_rfl⟩
  have u (j : ℤ) : w.vertex (w.X j) (j+1) := by
    unfold vertex
    rw [add_sub_cancel_right]
    exact ⟨le_rfl,w.mono (by omega)⟩
  have middle : w.vertex (w.X i+x) (i+k+1) := by
    unfold vertex
    rw [add_sub_cancel_right]
    unfold centered at h
    omega
  apply (w.linked_iff_shared k (k+1) hk (by omega) (by omega) bk).mpr
  refine ⟨x,(w.mem_pairs x k).mpr ⟨by omega,by omega,hk,by omega,
    w.X i,i+1,u i,?_,?_⟩,(w.mem_pairs x (k+1)).mpr
    ⟨by omega,by omega,by omega,bk,w.X i,i,l i,?_,?_⟩⟩
  · rw [show i+1+k=i+k+1 by omega]
    exact middle
  · rw [h₃,show i+1+2*k=i+2*k+1 by omega]
    exact l _
  · rw [← add_assoc]
    exact middle
  · rw [h₃,show i+2*(k+1)=i+2*k+1+1 by omega]
    exact u _

theorem complementary_link (i k : ℤ) (hk : 0 ≤ k) (hs : s = 4*k+2)
    (odd : r%2 = 1) (h : w.centered i k) (h' : w.centered (i+2*k+1) k) :
    w.linkedRows k (k+1) := by
  by_cases e : (w.X (i+2*k+1)-w.X i)%2 = 0
  · exact w.centered_link i k hk (by omega) e h
  · apply w.centered_link (i+2*k+1) k hk (by omega) _ h'
    rw [show i+2*k+1+2*k+1 = i+s by omega,w.periodic]
    omega

def offCenter (i k : ℤ) : Prop :=
  let a := w.X (i+k) - w.X i
  let b := w.X (i+k+1) - w.X (i+k)
  let c := w.X (i+2*k+1) - w.X (i+k+1)
  a > b+c ∨ c > a+b

theorem ten_constraint (i : ℤ) (hs : s = 10) (odd : r%2 = 1)
    (cut : ¬ w.linkedRows 2 3) : w.offCenter i 2 ∨ w.offCenter (i+5) 2 := by
  by_contra h
  have hi : w.centered i 2 ∧ w.centered (i+5) 2 := by
    unfold offCenter at h
    unfold centered
    dsimp only at h
    omega
  exact cut (w.complementary_link i 2 (by omega) (by omega) odd hi.1
    (by rw [show i+2*2+1 = i+5 by omega]; exact hi.2))


/-! ## Counting when every row after zero meets a lower-ranked row -/

def admissible (s k : ℤ) : Prop := 0 ≤ k ∧ 2*k ≤ s

def earlier (f : ℤ → ℕ) (x k : ℤ) : Prop :=
  ∃ j, (x,j) ∈ w.pairs ∧ f j < f k

noncomputable def label (f : ℤ → ℕ) (p : ℤ × ℤ) : ℤ := by
  classical
  exact if w.earlier f p.1 p.2 then r/2+p.2 else p.1

lemma column_label (f : ℤ → ℕ) (x : ℤ) (hx : 0 ≤ x) (bx : 2*x ≤ r) :
    ∃ p ∈ w.pairs, w.label f p = x := by
  classical
  obtain ⟨i,hi⟩ := w.column x hx bx
  have ex : ∃ m, ∃ k, (x,k) ∈ w.pairs ∧ f k = m := ⟨f i,i,hi,rfl⟩
  obtain ⟨k,hk,hf⟩ := Nat.find_spec ex
  have hn : ¬ w.earlier f x k := by
    rintro ⟨j,hj,h⟩
    have hm : Nat.find ex ≤ f j := Nat.find_min' ex ⟨j,hj,rfl⟩
    omega
  exact ⟨(x,k),hk,by simp only [label,ite_eq_right hn]⟩

theorem ranked_bound (f : ℤ → ℕ)
    (prior : ∀ k, 1 ≤ k → 2*k ≤ s →
      ∃ j, admissible s j ∧ w.linkedRows j k ∧ f j < f k) :
    r/2 + s/2 ≤ w.N := by
  have hr := w.hr
  have hs := w.hs
  have size : (Icc 0 (r/2+s/2) : Finset ℤ).card ≤ w.pairs.card := by
    apply card_le_card_of_surjOn (w.label f)
    intro z hz
    obtain ⟨a,b⟩ := mem_Icc.mp hz
    by_cases h : z ≤ r/2
    · exact w.column_label f z a (by omega)
    · let k := z-r/2
      have hk : 1 ≤ k ∧ 2*k ≤ s := by unfold k; omega
      obtain ⟨j,⟨hj,bj⟩,e,hf⟩ := prior k hk.1 hk.2
      obtain ⟨x,hx,hk'⟩ := (w.linked_iff_shared j k hj bj (by omega) hk.2).mp e
      have hp : w.earlier f x k := ⟨j,hx,hf⟩
      exact ⟨(x,k),hk',by simp only [label,ite_eq_left hp]; unfold k; omega⟩
  rw [Int.card_Icc] at size
  unfold N
  omega


/-! ## Connectivity stated as a finite cut condition -/

def cutCondition : Prop :=
  ∀ A : Set ℤ, (∀ k ∈ A, admissible s k) → 0 ∉ A → A.Nonempty →
    ∃ k ∈ A, ∃ j ∉ A, admissible s j ∧ w.linkedRows j k

def arrival : ℕ → ℤ → Prop
  | 0,k => k = 0
  | m+1,k => ∃ j, admissible s j ∧ arrival m j ∧ w.linkedRows j k

lemma accessible (cuts : w.cutCondition) (k : ℤ) (hk : admissible s k) :
    ∃ m, w.arrival m k := by
  let A : Set ℤ := {l | admissible s l ∧ ¬ ∃ m, w.arrival m l}
  by_contra hn
  have hz : 0 ∉ A := fun h => h.2 ⟨0,rfl⟩
  obtain ⟨l,hl,j,hj,ok,e⟩ := cuts A (fun _ h => h.1) hz ⟨k,hk,hn⟩
  have hit : ∃ m, w.arrival m j := by
    by_contra bad
    exact hj ⟨ok,bad⟩
  obtain ⟨m,hm⟩ := hit
  exact hl.2 ⟨m+1,j,ok,hm,e⟩

theorem cut_bound (cuts : w.cutCondition) : r/2 + s/2 ≤ w.N := by
  classical
  let f := fun k => if hk : admissible s k then Nat.find (w.accessible cuts k hk) else 0
  apply w.ranked_bound f
  intro k hk bk
  have ok : admissible s k := ⟨by omega,bk⟩
  have ex := w.accessible cuts k ok
  have e : w.arrival (Nat.find ex) k := Nat.find_spec ex
  have eq : f k = Nat.find ex := by simp only [f,dite_eq_left ok]
  cases m : Nat.find ex with
  | zero =>
    rw [m] at e
    change k = 0 at e
    omega
  | succ n =>
    rw [m] at e
    obtain ⟨j,hj,hd,g⟩ := e
    refine ⟨j,hj,g,?_⟩
    have he : f j = Nat.find (w.accessible cuts j hj) := by simp only [f,dite_eq_left hj]
    have hh := Nat.find_min' (w.accessible cuts j hj) hd
    omega

theorem cut_endpoint (odd : (r+s)%2 = 1) (cuts : w.cutCondition) :
    (r+s-1)/2 ≤ w.N := by
  have := w.cut_bound cuts
  omega


/-- Query only initial singletons against earlier rows and all nonempty
subsets of the remaining rows against their full complement. -/
theorem reduced_cuts (q : ℤ)
    (initial : ∀ k, 1 ≤ k → 2*k ≤ s → k ≤ q →
      ∃ j, 0 ≤ j ∧ j < k ∧ w.linkedRows j k)
    (tail : ∀ A : Set ℤ, (∀ k ∈ A, q < k ∧ 2*k ≤ s) → A.Nonempty →
      ∃ k ∈ A, ∃ j ∉ A, admissible s j ∧ w.linkedRows j k) :
    w.cutCondition := by
  intro A ok hz ne
  obtain ⟨k,hk,least⟩ := Int.exists_least_of_bdd (P := fun k => k ∈ A)
    ⟨0,fun i hi => (ok i hi).1⟩ ne
  by_cases head : k ≤ q
  · have hn : k ≠ 0 := fun e => hz (e ▸ hk)
    obtain ⟨a,b⟩ := ok k hk
    obtain ⟨j,hj,h,e⟩ := initial k (by omega) b head
    exact ⟨k,hk,j,fun hj' => (not_le_of_gt h) (least _ hj'),⟨hj,by omega⟩,e⟩
  · exact tail A (fun i hi => ⟨by have := least _ hi; omega,(ok i hi).2⟩) ne

theorem reduced_endpoint (q : ℤ) (odd : (r+s)%2 = 1)
    (initial : ∀ k, 1 ≤ k → 2*k ≤ s → k ≤ q →
      ∃ j, 0 ≤ j ∧ j < k ∧ w.linkedRows j k)
    (tail : ∀ A : Set ℤ, (∀ k ∈ A, q < k ∧ 2*k ≤ s) → A.Nonempty →
      ∃ k ∈ A, ∃ j ∉ A, admissible s j ∧ w.linkedRows j k) :
    (r+s-1)/2 ≤ w.N :=
  w.cut_endpoint odd (w.reduced_cuts q initial tail)

#print axioms complementary_link
#print axioms ten_constraint
#print axioms finite_row
#print axioms encode_low
#print axioms encode_high
#print axioms encode_disjoint
#print axioms fits_iff
#print axioms linked_iff_shared
#print axioms ranked_bound
#print axioms cut_bound
#print axioms cut_endpoint
#print axioms reduced_endpoint

end Circle
end BinaryCircle
