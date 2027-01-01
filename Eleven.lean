import RowCuts

/-!
# Counting surplus first, then using the row graph

The columns represented more than once among the first q+1 rows
supply credit for entire components missing these rows. The theorem
is unconditional, with a criterion involving the separated sets of
the row graph. It allows disconnected row graphs.
-/

namespace BinaryCircle
open Finset
namespace Circle

variable {r s : ℤ} (w : Circle r s)

/-- A repeated coordinate in rows 0 through q. A column represented
in t of these rows contributes t-1 pairs to this set. -/
noncomputable def repeats (q : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact w.pairs.filter fun p =>
    p.2 ≤ q ∧ ∃ j, (p.1,j) ∈ w.pairs ∧ j < p.2

lemma mem_repeats (q x k : ℤ) :
    (x,k) ∈ w.repeats q ↔ (x,k) ∈ w.pairs ∧ k ≤ q ∧
      ∃ j, (x,j) ∈ w.pairs ∧ j < k := by
  classical
  simp only [repeats,mem_filter]

def pathFrom (q : ℤ) : ℕ → ℤ → Prop
  | 0,k => k ≤ q
  | n+1,k => ∃ j, admissible s j ∧ pathFrom q n j ∧ w.linkedRows j k

noncomputable def level (q k : ℤ) : ℕ := by
  classical
  exact if k ≤ q then k.toNat
    else if h : ∃ n, w.pathFrom q n k then q.toNat + 1 + Nat.find h else 0

lemma level_base {q k : ℤ} (h : k ≤ q) : w.level q k = k.toNat := by
  simp only [level,ite_eq_left h]

open scoped Classical in
lemma level_late {q k : ℤ} (h : q < k) (ex : ∃ n, w.pathFrom q n k) :
    w.level q k = q.toNat + 1 + Nat.find ex := by
  classical
  simp only [level,ite_eq_right (not_le.mpr h),dite_eq_left ex]

lemma late_parent {q k : ℤ} (h : q < k) (hk : admissible s k)
    (ex : ∃ n, w.pathFrom q n k) :
    ∃ x, (x,k) ∈ w.pairs ∧ w.earlier (w.level q) x k := by
  classical
  have h₁ := w.level_late h ex
  have e : w.pathFrom q (Nat.find ex) k := Nat.find_spec ex
  cases m : Nat.find ex with
  | zero =>
    rw [m] at e
    change k ≤ q at e
    omega
  | succ n =>
    rw [m] at e
    obtain ⟨j,⟨hj,bj⟩,path,link⟩ := e
    obtain ⟨x,hx,hy⟩ := (w.linked_iff_shared j k hj bj hk.1 hk.2).mp link
    refine ⟨x,hy,j,hx,?_⟩
    rcases le_or_gt j q with lo|hi
    · rw [w.level_base lo]
      omega
    · have hit : ∃ n, w.pathFrom q n j := ⟨n,path⟩
      have := Nat.find_min' hit path
      rw [w.level_late hi hit]
      omega

def separated (A : Finset ℤ) : Prop :=
  ∀ k ∈ A, ∀ j ∉ A, admissible s j → ¬ w.linkedRows j k

noncomputable def missing (q : ℤ) : Finset ℤ := by
  classical
  exact (Icc (q+1) (s/2)).filter fun k => ¬ ∃ n, w.pathFrom q n k

lemma missed_iff (q k : ℤ) :
    k ∈ w.missing q ↔ q < k ∧ 2*k ≤ s ∧ ¬ ∃ n, w.pathFrom q n k := by
  classical
  rw [missing,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨by omega,by omega,h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨⟨by omega,by omega⟩,h⟩

lemma missed_separated (q : ℤ) : w.separated (w.missing q) := by
  intro k hk j hj ok e
  obtain ⟨_,_,h⟩ := (w.missed_iff q k).mp hk
  have ex : ∃ n, w.pathFrom q n j := by
    by_contra bad
    have hq : q < j := by
      by_contra! c
      exact bad ⟨0,c⟩
    exact hj ((w.missed_iff q j).mpr ⟨hq,ok.2,bad⟩)
  obtain ⟨n,hn⟩ := ex
  exact h ⟨n+1,j,ok,hn,e⟩


theorem repeats_bound (q : ℤ) (hq : 0 ≤ q) :
    r/2 + (s/2-q) + ((w.repeats q).card : ℤ) - (w.missing q).card ≤ w.N := by
  classical
  let D := w.pairs.filter fun p => w.earlier (w.level q) p.1 p.2
  have sub : D ⊆ w.pairs := filter_subset _ _
  have inc : w.repeats q ⊆ D := by
    rintro ⟨x,k⟩ h
    obtain ⟨hp,hk,j,hj,hjk⟩ := (w.mem_repeats q x k).mp h
    have nonneg := ((w.mem_pairs x j).mp hj).2.2.1
    refine mem_filter.mpr ⟨hp,j,hj,?_⟩
    change w.level q j < w.level q k
    rw [w.level_base (le_trans hjk.le hk),w.level_base hk]
    omega
  have reserve : (Icc 0 (r/2) : Finset ℤ).card ≤ (w.pairs \ D).card := by
    apply card_le_card_of_surjOn Prod.fst
    intro x hx
    obtain ⟨a,b⟩ := mem_Icc.mp hx
    obtain ⟨k,hk⟩ := w.column x a (by omega)
    let f := w.level q
    have ex : ∃ m, ∃ j, (x,j) ∈ w.pairs ∧ f j = m := ⟨f k,k,hk,rfl⟩
    obtain ⟨j,hj,hf⟩ := Nat.find_spec ex
    refine ⟨(x,j),mem_sdiff.mpr ⟨hj,?_⟩,rfl⟩
    intro hd
    obtain ⟨t,ht,lt⟩ := (mem_filter.mp hd).2
    have hm : Nat.find ex ≤ f t := Nat.find_min' ex ⟨t,ht,rfl⟩
    change f t < f j at lt
    omega
  let V := Icc (q+1) (s/2)
  have extra : (V \ w.missing q).card ≤ (D \ w.repeats q).card := by
    apply card_le_card_of_surjOn Prod.snd
    intro k hk
    obtain ⟨h,g⟩ := mem_sdiff.mp hk
    obtain ⟨l,u⟩ := mem_Icc.mp h
    have ex : ∃ n, w.pathFrom q n k := by
      by_contra bad
      exact g ((w.missed_iff q k).mpr ⟨by omega,by omega,bad⟩)
    obtain ⟨x,hx,he⟩ := w.late_parent (show q < k by omega) ⟨by omega,by omega⟩ ex
    refine ⟨(x,k),mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx,he⟩,?_⟩,rfl⟩
    intro hr
    have := ((w.mem_repeats q x k).mp hr).2.1
    omega
  have missed : w.missing q ⊆ V := by
    intro k hk
    have := (w.missed_iff q k).mp hk
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have size := card_sdiff_add_card_eq_card missed
  have := card_sdiff_add_card_eq_card sub
  have h' := card_sdiff_add_card_eq_card inc
  have sizeV : s/2-q ≤ (V.card : ℤ) := by
    unfold V
    rw [Int.card_Icc]
    omega
  rw [Int.card_Icc] at reserve
  have hr := w.hr
  unfold N
  omega

theorem surplus_endpoint (q : ℤ) (hq : 0 ≤ q) (odd : (r+s)%2 = 1)
    (pay : ∀ A : Finset ℤ, A ⊆ Icc (q+1) (s/2) → w.separated A →
      q + (A.card : ℤ) ≤ (w.repeats q).card) :
    (r+s-1)/2 ≤ w.N := by
  have paid := pay (w.missing q) (by
    intro k hk
    have := (w.missed_iff q k).mp hk
    exact mem_Icc.mpr ⟨by omega,by omega⟩) (w.missed_separated q)
  have bound := w.repeats_bound q hq
  omega


theorem repeats_identity : w.N = r/2 + ((w.repeats (s/2)).card : ℤ) := by
  classical
  let A := w.pairs \ w.repeats (s/2)
  have sub : w.repeats (s/2) ⊆ w.pairs := filter_subset _ _
  have count : A.card = (Icc 0 (r/2) : Finset ℤ).card := by
    apply le_antisymm
    · apply card_le_card_of_injOn Prod.fst
      · rintro ⟨x,k⟩ hp
        obtain ⟨a,b,_⟩ := (w.mem_pairs _ _).mp (mem_sdiff.mp hp).1
        exact mem_Icc.mpr ⟨a,show x ≤ r/2 by omega⟩
      · rintro ⟨x,k⟩ hk ⟨y,j⟩ hj eq
        change x = y at eq
        subst y
        obtain ⟨a,b⟩ := mem_sdiff.mp hk
        obtain ⟨c,d⟩ := mem_sdiff.mp hj
        rcases lt_trichotomy k j with e|e|e
        · have := (w.mem_pairs x j).mp c
          exact (d ((w.mem_repeats (s/2) x j).mpr ⟨c,by omega,k,a,e⟩)).elim
        · rw [e]
        · have := (w.mem_pairs x k).mp a
          exact (b ((w.mem_repeats (s/2) x k).mpr ⟨a,by omega,j,c,e⟩)).elim
    · apply card_le_card_of_surjOn Prod.fst
      intro x hx
      obtain ⟨a,b⟩ := mem_Icc.mp hx
      obtain ⟨k,hk⟩ := w.column x a (by omega)
      obtain ⟨j,hj,minimal⟩ :=
        Int.exists_least_of_bdd (P := fun j => (x,j) ∈ w.pairs)
          ⟨0,fun y hy => ((w.mem_pairs _ _).mp hy).2.2.1⟩ ⟨k,hk⟩
      refine ⟨(x,j),mem_sdiff.mpr ⟨hj,?_⟩,rfl⟩
      intro extra
      obtain ⟨_,_,i,hi,e⟩ := (w.mem_repeats (s/2) x j).mp extra
      exact (not_le_of_gt e) (minimal _ hi)
  have size := card_sdiff_add_card_eq_card sub
  unfold A at count
  rw [Int.card_Icc] at count
  have := w.hr
  unfold N
  omega


/-! ## Computing the repeats row by row -/

noncomputable def newRepeats (k : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact w.pairs.filter fun p => p.2 = k ∧ ∃ j, (p.1,j) ∈ w.pairs ∧ j < k

noncomputable def repeatCount (k : ℤ) : ℤ := (w.newRepeats k).card

lemma repeat_nonneg (k : ℤ) : 0 ≤ w.repeatCount k := by
  unfold repeatCount
  omega

lemma count_step (k : ℤ) :
    ((w.repeats k).card : ℤ) = ((w.repeats (k-1)).card : ℤ) + w.repeatCount k := by
  classical
  have union : w.repeats k = w.repeats (k-1) ∪ w.newRepeats k := by
    ext ⟨x,j⟩
    simp only [mem_repeats,mem_union,newRepeats,mem_filter]
    constructor
    · rintro ⟨p,h,e⟩
      by_cases eq : j = k
      · exact Or.inr ⟨p,eq,by simpa only [eq] using e⟩
      · exact Or.inl ⟨p,by omega,e⟩
    · rintro (⟨p,h,e⟩|⟨p,eq,e⟩)
      · exact ⟨p,by omega,e⟩
      · exact ⟨p,by omega,by simpa only [eq] using e⟩
  have dis : Disjoint (w.repeats (k-1)) (w.newRepeats k) := by
    rw [disjoint_left]
    rintro ⟨x,j⟩ a b
    have h := ((w.mem_repeats (k-1) x j).mp a).2.1
    have e : j = k := (mem_filter.mp b).2.1
    omega
  rw [union,card_union_of_disjoint dis,Nat.cast_add,repeatCount]

def duplicated (k x : ℤ) : Prop :=
  (x,k) ∈ w.pairs ∧ ∃ j, (x,j) ∈ w.pairs ∧ j < k

lemma mem_new (k x : ℤ) : (x,k) ∈ w.newRepeats k ↔ w.duplicated k x := by
  classical
  simp only [newRepeats,mem_filter,duplicated,true_and]

lemma no_repeats (k : ℤ) :
    w.repeatCount k = 0 ↔ ∀ x, ¬ w.duplicated k x := by
  classical
  simp only [repeatCount,Nat.cast_eq_zero,card_eq_zero]
  constructor
  · intro h x e
    have := (w.mem_new k x).mpr e
    rw [h] at this
    exact notMem_empty _ this
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,j⟩ p
    have eq : j = k := (mem_filter.mp p).2.1
    subst j
    exact h x ((w.mem_new k x).mp p)

lemma one_repeat (k : ℤ) :
    w.repeatCount k ≤ 1 ↔ ∃ u, 0 ≤ u ∧ 2*u ≤ r ∧ ∀ x, w.duplicated k x → x = u := by
  classical
  constructor
  · intro h
    by_cases e : ∃ x, w.duplicated k x
    · obtain ⟨x,hx⟩ := e
      obtain ⟨a,b,_⟩ := (w.mem_pairs x k).mp hx.1
      refine ⟨x,a,b,?_⟩
      intro y hy
      have hc : (w.newRepeats k).card ≤ 1 := by unfold repeatCount at h; omega
      have eq := Finset.card_le_one.mp hc _ ((w.mem_new k y).mpr hy) _ ((w.mem_new k x).mpr hx)
      exact congrArg Prod.fst eq
    · exact ⟨0,le_rfl,by have := w.hr; omega,fun x hx => (e ⟨x,hx⟩).elim⟩
  · rintro ⟨u,_,_,h⟩
    have each (p : ℤ × ℤ) (hp : p ∈ w.newRepeats k) : p = (u,k) := by
      obtain ⟨x,j⟩ := p
      have eq : j = k := (mem_filter.mp hp).2.1
      subst j
      exact Prod.ext (h x ((w.mem_new k x).mp hp)) rfl
    have hc : (w.newRepeats k).card ≤ 1 :=
      Finset.card_le_one.mpr (fun _ ha _ hb => (each _ ha).trans (each _ hb).symm)
    unfold repeatCount
    omega

lemma encode_single (a b c d u : ℤ) :
    (∀ x, a ≤ x → x ≤ b → c ≤ x → x ≤ d → x = u) ↔
      a > b ∨ c > d ∨ b < c ∨ d < a ∨ ((a ≥ u ∨ c ≥ u) ∧ (b ≤ u ∨ d ≤ u)) := by
  constructor
  · intro h
    by_contra hn
    have hlo := h (max a c) (by omega) (by omega) (by omega) (by omega)
    have hhi := h (min b d) (by omega) (by omega) (by omega) (by omega)
    omega
  · intro h x a b c d
    omega


theorem first_positive (hs : 2 ≤ s) (odd : (r+s)%2 = 1) :
    1 ≤ w.repeatCount 1 := by
  have centeredZero (i : ℤ) : w.balancedAt 0 i := by
    simpa [balancedAt,span] using (w.gap_bounds (i+1)).1
  obtain ⟨x,h₁,h₂⟩ := w.balanced_overlap 0 (by omega) odd centeredZero
  have hit : w.duplicated 1 x := ⟨h₂,0,h₁,by omega⟩
  have hc := w.repeat_nonneg 1
  by_contra h
  exact (w.no_repeats 1).mp (by omega) x hit

theorem zero_forces_off (i k : ℤ) (hk : 0 ≤ k) (bk : 2*(k+1) ≤ s)
    (hz : w.repeatCount (k+1) = 0)
    (even : (w.X (i+2*k+1)-w.X i)%2 = 0) :
    w.offCenter i k := by
  by_contra h
  have mid : w.centered i k := by
    unfold offCenter at h
    unfold centered
    dsimp only at h
    omega
  have e := w.centered_link i k hk bk even mid
  obtain ⟨x,hx,hy⟩ := (w.linked_iff_shared k (k+1) hk (by omega) (by omega) bk).mp e
  exact (w.no_repeats (k+1)).mp hz x ⟨hy,k,hx,by omega⟩


theorem zero_some_off (k : ℕ) (bk : 2*((k : ℤ)+1) ≤ s) (odd : (r+s)%2 = 1)
    (hz : w.repeatCount ((k : ℤ)+1) = 0) :
    ∃ i, w.offCenter i k := by
  obtain ⟨i,h⟩ := w.some_even_window k odd
  unfold window span at h
  rw [← add_assoc] at h
  exact ⟨i,w.zero_forces_off i k (by omega) bk hz h⟩

/-! ## A square omitting exactly one vertical letter -/

theorem last_type (m : ℤ) (hm : 0 ≤ m) (hs : s = 2*m+1) (even : r%2 = 0) :
    (r/2,m) ∈ w.pairs := by
  let short := fun i : ℤ => w.X (i+m) - w.X i ≤ r/2
  have step (i : ℤ) : w.X (i+m+1+m) = w.X i+r := by
    rw [show i+m+1+m = i+s by omega,w.periodic]
  have exists_pair : ∃ i, short i ∧ short (i+m+1) := by
    by_contra fail
    have alt (i : ℤ) : short (i+m+1) ↔ ¬ short i := by
      constructor
      · exact fun h hi => fail ⟨i,hi,h⟩
      · unfold short
        rw [step]
        have h := w.mono (show i+m ≤ i+m+1 by omega)
        omega
    have stable (i : ℤ) : short (i+1) ↔ short i := by
      have pe : short (i+m+1+m+1) ↔ short (i+1) := by
        unfold short
        rw [show i+m+1+m+1+m = i+1+m+s by omega,
          show i+m+1+m+1 = i+1+s by omega,w.periodic,w.periodic]
        omega
      rw [← pe,alt (i+m+1),alt i,not_not]
    have iter (n : ℕ) : short n ↔ short 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,stable,ih]
    have e := iter (m+1).toNat
    rw [Int.toNat_of_nonneg (by omega),← zero_add m,alt 0] at e
    have hn : ¬ short 0 := fun h => e.mpr h h
    exact hn (e.mp hn)
  obtain ⟨i,h,h'⟩ := exists_pair
  unfold short at h h'
  rw [step] at h'
  have := w.hr
  apply (w.mem_pairs _ _).mpr
  refine ⟨by omega,by omega,hm,by omega,w.X i,i+1,?_,?_,?_⟩
  · unfold vertex
    rw [add_sub_cancel_right]
    exact ⟨le_rfl,w.mono (by omega)⟩
  · unfold vertex
    rw [show i+1+m-1 = i+m by omega,show i+1+m = i+m+1 by omega]
    omega
  · unfold vertex
    rw [show i+1+2*m = i+s by omega,w.periodic]
    have hlast := w.mono (show i+s-1 ≤ i+s by omega)
    rw [w.periodic] at hlast
    omega


/-- On a rise between positive gaps with a positive predecessor, a
difference of three from any larger gap gives two repeated points. -/
theorem rise_bound (i j : ℤ) (hs : 2 ≤ s) (one : w.repeatCount 1 ≤ 1)
    (left : w.X i < w.X (i+1)) (mid : w.X (i+1) < w.X (i+2))
    (rise : w.X (i+2)-w.X (i+1) < w.X (i+3)-w.X (i+2)) :
    w.X (j+1)-w.X j ≤ w.X (i+2)-w.X (i+1)+2 := by
  by_contra big
  obtain ⟨u,_,_,eq⟩ := (w.one_repeat 1).mp one
  let l := (w.X (i+2)-w.X (i+1)+1)/2
  have h (x : ℤ) (hx : l ≤ x) (bx : x ≤ l+1) : x = u := by
    apply eq x
    have hb := w.gap_i j
    unfold l at hx bx
    refine ⟨(w.fits_iff 1 x (by omega) hs).mp ⟨i,?_⟩,0,
      (w.fits_iff 0 x (by omega) (by omega)).mp ⟨j,?_⟩,by omega⟩
    · unfold first last
      rw [ite_eq_right (by omega : (1 : ℤ) ≠ 0),ite_eq_right (by omega : (1 : ℤ) ≠ 0)]
      rw [mul_one,show i+1+1=i+2 by omega,show i+2+1=i+3 by omega]
      omega
    · unfold first last
      rw [ite_eq_left rfl,ite_eq_left rfl]
      omega
  have h₁ := h l le_rfl (by omega)
  have h₂ := h (l+1) (by omega) le_rfl
  omega


theorem forward_spread (i : ℤ) (m : ℕ) (hs : 2 ≤ s)
    (one : w.repeatCount 1 ≤ 1) (pos : ∀ j, 0 < w.gap j) :
    w.gap (i+m) ≤ w.gap i + 2 := by
  by_contra big
  have small (j : ℤ) (hj : w.gap j ≤ w.gap i) : w.gap (j+1) ≤ w.gap i := by
    by_contra bad
    have left := pos (j-1)
    have mid := pos j
    have h := w.rise_bound (j-2) (i+m-1) hs one
    unfold gap at *
    rw [show j-2+1=j-1 by omega,show j-2+2=j by omega,
      show j-2+3=j+1 by omega,sub_add_cancel] at h
    rw [add_sub_cancel_right] at bad
    rw [show j-1-1=j-2 by omega] at left
    have := h (by omega) (by omega) (by omega)
    omega
  have chain (n : ℕ) : w.gap (i+n) ≤ w.gap i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact small _ ih
  have := chain m
  omega


/-- The external tests for eleven vertical letters have two parts.
At most one of the last three rows can have zero repeats. If the
first two positive rows contribute only one each, none can. -/
theorem eleven_endpoint (hs : s = 11) (odd : (r+s)%2 = 1)
    (b : 1 ≤ w.repeatCount 2)
    (cd : 1 ≤ w.repeatCount 3 + w.repeatCount 4)
    (ce : 1 ≤ w.repeatCount 3 + w.repeatCount 5)
    (de : 1 ≤ w.repeatCount 4 + w.repeatCount 5)
    (tight : w.repeatCount 1 ≤ 1 → w.repeatCount 2 ≤ 1 →
      1 ≤ w.repeatCount 3 ∧ 1 ≤ w.repeatCount 4 ∧ 1 ≤ w.repeatCount 5) :
    (r+s-1)/2 ≤ w.N := by
  apply w.surplus_endpoint 5 (by omega) odd
  intro A hA _
  have empty : A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := mem_Icc.mp (hA hi)
    omega
  rw [empty,card_empty]
  have a := w.first_positive (by omega) odd
  have c := w.repeat_nonneg 3
  have d := w.repeat_nonneg 4
  have e := w.repeat_nonneg 5
  have t₁ := w.count_step 1
  have t₂ := w.count_step 2
  have t₃ := w.count_step 3
  have t₄ := w.count_step 4
  have t₅ := w.count_step 5
  norm_num only [Int.reduceSub] at t₁ t₂ t₃ t₄ t₅
  by_cases low : w.repeatCount 1 ≤ 1 ∧ w.repeatCount 2 ≤ 1
  · have := tight low.1 low.2
    omega
  · omega

#print axioms repeats_bound
#print axioms surplus_endpoint
#print axioms no_repeats
#print axioms one_repeat
#print axioms encode_single
#print axioms eleven_endpoint
#print axioms first_positive
#print axioms zero_forces_off
#print axioms rise_bound
#print axioms zero_some_off
#print axioms last_type
#print axioms forward_spread
#print axioms repeats_identity

end Circle
end BinaryCircle
