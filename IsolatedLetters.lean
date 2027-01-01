import SparseGaps

/-!
# Inserting a partner after each occurrence of a letter

The compressed word has r ones and s excess zeros.
In the expanded word, horizontal steps are zeros and vertical steps are
ones. The new word has r isolated ones and r+s zeros.
-/

namespace BinaryCircle
open Finset
namespace Circle

variable {r s : ℤ} (w : Circle r s)


/-! ## Finding a second type at every row below the half-period -/

lemma step_inside {u k : ℤ} (hk : 0 < k) (bk : 2*k < s) (h : w.step u k) :
    (u,k) ∈ w.pairs := by
  apply (w.mem_pairs u k).mpr
  refine ⟨?_,?_,hk.le,bk.le,h⟩
  · obtain ⟨x,i,p,q,_⟩ := h
    have := w.vertex_order p q (by omega)
    omega
  · obtain ⟨x,i,p,_,q⟩ := h
    have := w.vertex_order q (w.vertex_shift p) (by omega)
    omega

lemma strict_or_flat (k : ℤ) (hk : 0 < k) :
    (∃ i, w.X (i-1) + w.X (i+2*k-1) < 2*w.X (i+k-1) ∧
       2*w.X (i+k) ≤ w.X i + w.X (i+2*k)) ∨
    ∀ i, w.X i + w.X (i+2*k) = 2*w.X (i+k) := by
  let D := fun i : ℤ => w.X (i+k) - w.X i
  have period (i n : ℤ) : D (i+n*s) = D i := by
    unfold D
    rw [show i+n*s+k=i+k+n*s by omega,periodic_mul,periodic_mul]
    omega
  by_cases hx : ∃ i, D (i+k) < D i
  · left
    obtain ⟨j,hj⟩ := hx
    obtain ⟨u,_,hu⟩ := w.crossing k hk
    have grow : D u ≤ D (u+k) := by
      unfold D
      rw [show u+k+k=u+2*k by omega]
      omega
    let n := max (j-u) 0
    have hn : 0 ≤ n ∧ j-u ≤ n := by unfold n; omega
    have hs := w.hs
    obtain ⟨i,⟨hi,gi⟩,hmin⟩ :=
      Int.exists_least_of_bdd (P := fun i => j ≤ i ∧ D i ≤ D (i+k))
        ⟨j,fun _ h => h.1⟩ ⟨u+n*s,by nlinarith,by
          rw [show u+n*s+k=u+k+n*s by omega,period,period]
          exact grow⟩
    have hji : j < i := by
      rcases hi.eq_or_lt with he|h
      · subst i
        omega
      · exact h
    have ip : D (i-1+k) < D (i-1) := by
      by_contra! h
      have := hmin (i-1) ⟨by omega,h⟩
      omega
    unfold D at ip gi
    rw [show i-1+k=i+k-1 by omega,show i+k-1+k=i+2*k-1 by omega] at ip
    rw [show i+k+k=i+2*k by omega] at gi
    exact ⟨i,by omega,by omega⟩
  · right
    push Not at hx
    intro i
    have walk (m : ℕ) : D (i+k) ≤ D (i+k+m*k) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
        exact ih.trans (hx _)
    have hs := w.hs
    have hend := walk (s-1).toNat
    rw [show i+k+((s-1).toNat : ℤ)*k = i+k*s by
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ s-1)]; ring,period] at hend
    have he := le_antisymm (hx i) hend
    unfold D at he
    rw [show i+k+k=i+2*k by omega] at he
    omega


lemma two_steps (k i : ℤ)
    (h : ∀ j, 1 ≤ w.gap j)
    (hl : w.X (i-1) + w.X (i+2*k-1) < 2*w.X (i+k-1) ∨ 2 ≤ w.gap i)
    (hu : 2*w.X (i+k) ≤ w.X i + w.X (i+2*k))
    (hb : w.X (i-1) + w.X (i+2*k-1) ≤ 2*w.X (i+k-1)) :
    ∃ u, w.step u k ∧ w.step (u+1) k := by
  have h0 := h i
  have h1 := h (i+k)
  have h2 := h (i+2*k)
  unfold gap at h0 h1 h2 hl
  let c := w.X (i+k)
  have witness (x y : ℤ) (l : w.X (i-1) ≤ x) (u : x ≤ w.X i)
      (m : w.X (i+k-1) ≤ y) (v : y ≤ c)
      (e : w.X (i+2*k-1) ≤ 2*y-x) (f : 2*y-x ≤ w.X (i+2*k)) :
      w.step (y-x) k := by
    refine ⟨x,i,⟨l,u⟩,?_,?_⟩
    · rw [show x+(y-x)=y by omega]
      exact ⟨m,v⟩
    · rw [show x+2*(y-x)=2*y-x by omega]
      exact ⟨e,f⟩
  rcases hu.eq_or_lt with he|ht
  · have first : w.step (c-w.X i) k := by
      apply witness
      all_goals (unfold c at *; omega)
    by_cases hleft : 2 ≤ w.X i - w.X (i-1)
    · refine ⟨c-w.X i,first,?_⟩
      rw [show c-w.X i+1=c-1-(w.X i-2) by omega]
      apply witness
      all_goals (unfold c at *; omega)
    · refine ⟨c-1-w.X i,?_,by rwa [show c-1-w.X i+1=c-w.X i by omega]⟩
      apply witness
      all_goals (unfold c at *; omega)
  · let x := max (w.X (i-1)) (2*c-w.X (i+2*k))
    refine ⟨c-(x+1),?_,?_⟩
    · apply witness
      all_goals (unfold x c at *; omega)
    · rw [show c-(x+1)+1=c-x by omega]
      apply witness
      all_goals (unfold x c at *; omega)

/-- Above the diagonal of letter counts, isolated vertical letters give
two consecutive horizontal counts for every strict half-period row. -/
theorem two_in_row (h : ∀ i, 1 ≤ w.gap i) (hr : s < r)
    (k : ℤ) (hk : 0 ≤ k) (bk : 2*k < s) :
    ∃ u, (u,k) ∈ w.pairs ∧ (u+1,k) ∈ w.pairs := by
  have large : ∃ i, 2 ≤ w.gap i := by
    by_contra! ht
    have h' := w.span_bounds h (fun i => show w.gap i ≤ 1 by have := ht i; omega) 0 s w.hs.le
    unfold span at h'
    rw [w.periodic] at h'
    omega
  rcases hk.eq_or_lt with he|hk'
  · subst k
    obtain ⟨i,hi⟩ := large
    have hb := (w.gap_bounds i).2
    unfold gap at hi
    refine ⟨0,w.zero_mem,?_⟩
    rw [mem_pairs]
    refine ⟨by omega,by omega,by omega,by omega,w.X (i-1),i,?_,?_,?_⟩
    all_goals (simp only [vertex,add_zero,mul_zero]; omega)
  have step2 : ∃ u, w.step u k ∧ w.step (u+1) k := by
    rcases w.strict_or_flat k hk' with ⟨i,hl,hu⟩|hf
    · exact w.two_steps k i h (Or.inl hl) hu hl.le
    · obtain ⟨i,hi⟩ := large
      apply w.two_steps k i h (Or.inr hi) (hf i).ge
      have he := hf (i-1)
      rw [show i-1+2*k=i+2*k-1 by omega,show i-1+k=i+k-1 by omega] at he
      exact he.le
  obtain ⟨u,hu,hv⟩ := step2
  exact ⟨u,w.step_inside hk' bk hu,w.step_inside hk' bk hv⟩


/-! ## Reserving one or two boundary pairs per row -/

def lowerIn (x k : ℤ) : Prop := ∃ y, (y,k) ∈ w.pairs ∧ y < x
def upperIn (x k : ℤ) : Prop := ∃ y, (y,k) ∈ w.pairs ∧ x < y

noncomputable def tag (p : ℤ × ℤ) : ℤ := by
  classical
  exact if w.lowerIn p.1 p.2 then
    (if 2*p.2 < s ∧ ¬ w.upperIn p.1 p.2 then 2*p.2+1 else s+p.1-p.2)
    else 2*p.2

lemma low_tag (k : ℤ) (hk : 0 ≤ k) (bk : 2*k ≤ s) :
    ∃ p ∈ w.pairs, w.tag p = 2*k := by
  obtain ⟨x,hx⟩ := w.row k hk bk
  obtain ⟨u,hu,hmin⟩ := Int.exists_least_of_bdd (P := fun y => (y,k) ∈ w.pairs)
    ⟨0,fun y h => ((w.mem_pairs _ _).mp h).1⟩ ⟨x,hx⟩
  have hn : ¬ w.lowerIn u k := fun ⟨y,hy,h⟩ => h.not_ge (hmin _ hy)
  exact ⟨(u,k),hu,by simp only [tag,ite_eq_right hn]⟩

lemma high_tag (h : ∀ i, 1 ≤ w.gap i) (hr : s < r)
    (k : ℤ) (hk : 0 ≤ k) (bk : 2*k < s) :
    ∃ p ∈ w.pairs, w.tag p = 2*k+1 := by
  obtain ⟨x,hx,hx'⟩ := w.two_in_row h hr k hk bk
  obtain ⟨u,hu,hmax⟩ := Int.exists_greatest_of_bdd (P := fun y => (y,k) ∈ w.pairs)
    ⟨r,fun y h => by have := (w.mem_pairs _ _).mp h; omega⟩ ⟨x,hx⟩
  have hp : w.lowerIn u k := ⟨x,hx,by have := hmax _ hx'; omega⟩
  have hn : ¬ w.upperIn u k := fun ⟨y,hy,h⟩ => h.not_ge (hmax _ hy)
  exact ⟨(u,k),hu,by simp only [tag,ite_eq_left hp,ite_eq_left (And.intro bk hn)]⟩

lemma inner_tag (k j : ℤ) (hp : (k+j,k) ∈ w.pairs)
    (hl : (k+j-1,k) ∈ w.pairs) (hu : 2*k < s → (k+j+1,k) ∈ w.pairs) :
    (k+j,k) ∈ w.pairs ∧ w.tag (k+j,k) = s+j := by
  have h₁ : w.lowerIn (k+j) k := ⟨k+j-1,hl,by omega⟩
  have h₂ : ¬ (2*k < s ∧ ¬ w.upperIn (k+j) k) :=
    fun ⟨h,h'⟩ => h' ⟨k+j+1,hu h,by omega⟩
  exact ⟨hp,by simp only [tag,ite_eq_left h₁,ite_eq_right h₂]; omega⟩

lemma count_tags (h : ∀ i, 1 ≤ w.gap i) (hr : s < r)
    (T : ℤ) (ht : 0 ≤ T)
    (gain : ∀ j, 1 ≤ j → j ≤ T → ∃ p ∈ w.pairs, w.tag p = s+j) :
    s + T ≤ w.N := by
  have hs := w.hs
  have bound : (Icc 0 (s+T) : Finset ℤ).card ≤ w.pairs.card := by
    apply card_le_card_of_surjOn w.tag
    intro x hx
    obtain ⟨hx,bx⟩ := mem_Icc.mp hx
    by_cases small : x ≤ s
    · by_cases he : x%2 = 0
      · obtain ⟨p,hp,e⟩ := w.low_tag (x/2) (by omega) (by omega)
        exact ⟨p,hp,by omega⟩
      · obtain ⟨p,hp,e⟩ := w.high_tag h hr (x/2) (by omega) (by omega)
        exact ⟨p,hp,by omega⟩
    · obtain ⟨p,hp,e⟩ := gain (x-s) (by omega) (by omega)
      exact ⟨p,hp,by omega⟩
  rw [Int.card_Icc] at bound
  unfold N
  omega

theorem isolated_lower (h : ∀ i, 1 ≤ w.gap i) (hr : s < r) : s ≤ w.N := by
  simpa using w.count_tags h hr 0 le_rfl (fun _ _ _ => by omega)


/-! ## Shearing the compressed circle -/

/-- Replace each 1 by 10 and then count zeros horizontally.
The i-th 1 has acquired exactly i extra zeros before it in the lift. -/
noncomputable def partner : Circle (r+s) r where
  X i := w.Y i + i
  mono := by
    intro i j hij
    change w.Y i+i ≤ w.Y j+j
    have h : w.Y i ≤ w.Y j := w.swap.mono hij
    omega
  periodic := by
    intro i
    rw [w.Y_periodic]
    omega
  hr := add_pos w.hr w.hs
  hs := w.hr

lemma partner_gap (i : ℤ) : 1 ≤ w.partner.gap i := by
  have h : w.Y (i-1) ≤ w.Y i := w.swap.mono (by omega)
  change 1 ≤ w.Y i + i - (w.Y (i-1) + (i-1))
  omega

/-- A vertex on column x, expressed in the coordinates before shearing. -/
lemma partner_vertex (x i : ℤ) :
    w.partner.vertex (x+i) x ↔ w.X (i-1) ≤ x ∧ x ≤ w.X (i+1) := by
  have hlo := w.Y_le_iff (x-1) (i+1)
  have hhi := w.Y_le_iff x (i-1)
  change w.Y (x-1) + (x-1) ≤ x+i ∧ x+i ≤ w.Y x+x ↔ _
  omega

lemma partner_corner (i δ : ℤ) (hl : -1 ≤ δ) (hu : δ ≤ 1) :
    w.partner.vertex (w.X i + (i+δ)) (w.X i) :=
  (w.partner_vertex _ _).mpr ⟨w.mono (by omega),w.mono (by omega)⟩

/-- The two endpoints of the progression are vertical edges of the
compressed word, and the midpoint lies on one of the two central rows. -/
def center (j : ℤ) : Prop :=
  ∃ i k, w.X (i+2*j) = w.X i+2*k ∧
    w.X (i+j-1) ≤ w.X i+k ∧ w.X i+k ≤ w.X (i+j+1)

lemma triple (i j k : ℤ) (he : w.X (i+2*j) = w.X i+2*k)
    (hl : w.X (i+j-1) ≤ w.X i+k) (hu : w.X i+k ≤ w.X (i+j+1))
    (δ : ℤ) (dl : -1 ≤ δ) (du : δ ≤ 1) :
    w.partner.step (k+j+δ) k := by
  refine ⟨w.X i+(i+(-δ)),w.X i,w.partner_corner i (-δ) (by omega) (by omega),?_,?_⟩
  · rw [show w.X i+(i+(-δ))+(k+j+δ)=w.X i+k+(i+j) by omega]
    exact (w.partner_vertex _ _).mpr ⟨hl,hu⟩
  · rw [show w.X i+(i+(-δ))+2*(k+j+δ)=w.X (i+2*j)+(i+2*j+δ) by omega,← he]
    exact w.partner_corner (i+2*j) δ dl du

def certificate (j k : ℤ) : Prop :=
  1 ≤ j ∧ 2*j < s ∧ ∃ i, w.X (i+2*j) = w.X i+2*k ∧
    w.X (i+j-1) ≤ w.X i+k ∧ w.X i+k ≤ w.X (i+j+1)

lemma partner_edge (j k : ℤ) (hc : w.certificate j k) :
    (k+j,k) ∈ w.partner.pairs ∧ w.partner.tag (k+j,k) = r+j := by
  obtain ⟨hj,bj,i,he,hl,hu⟩ := hc
  have h₀ := w.mono (show i ≤ i+2*j by omega)
  have h₁ := w.mono (show i+2*j ≤ i+s by omega)
  rw [periodic] at h₁
  have t := w.triple i j k he hl hu
  apply w.partner.inner_tag k j
  · rw [mem_pairs]
    exact ⟨by omega,by omega,by omega,by omega,by simpa using t 0 (by decide) (by decide)⟩
  · rw [mem_pairs]
    exact ⟨by omega,by omega,by omega,by omega,t (-1) (by decide) (by decide)⟩
  · intro h
    rw [mem_pairs]
    exact ⟨by omega,by omega,by omega,by omega,t 1 (by decide) (by decide)⟩

lemma partner_tag (j : ℤ) (hj : 1 ≤ j) (bj : 2*j < s) (hc : w.center j) :
    ∃ p ∈ w.partner.pairs, w.partner.tag p = r+j := by
  obtain ⟨i,k,he,hl,hu⟩ := hc
  exact ⟨_,w.partner_edge j k ⟨hj,bj,i,he,hl,hu⟩⟩

theorem partner_bound (T : ℤ) (ht : 0 ≤ T) (bt : 2*T < s)
    (hc : ∀ j, 1 ≤ j → j ≤ T → w.center j) :
    r+T ≤ w.partner.N := by
  have hs := w.hs
  apply w.partner.count_tags w.partner_gap (by omega) T ht
  exact fun j hj bj => w.partner_tag j hj (by omega) (hc j hj bj)


/-! ## A sufficient condition from parities of the compressed gaps -/

lemma downward (j : ℤ) (hj : 1 ≤ j) (bj : 2*j < s) :
    ∃ i, 2*w.X (i+j) ≤ w.X i+w.X (i+2*j) ∧
      w.X (i+1)+w.X (i+2*j+1) ≤ 2*w.X (i+j+1) := by
  let D := fun i : ℤ => w.X (i+j) - w.X i
  have bound (i : ℤ) : D i ≤ r := by
    have h := w.mono (show i+j ≤ i+s by omega)
    rw [w.periodic] at h
    unfold D
    omega
  obtain ⟨_,⟨u,rfl⟩,hmax⟩ :=
    Int.exists_greatest_of_bdd (P := fun x => ∃ i, D i = x)
      ⟨r,fun _ ⟨i,he⟩ => he ▸ bound i⟩ ⟨_,0,rfl⟩
  have hm (i : ℤ) : D i ≤ D u := hmax _ ⟨i,rfl⟩
  obtain ⟨i,⟨hi,h⟩,highest⟩ :=
    Int.exists_greatest_of_bdd (P := fun i => i < u ∧ D i ≤ D (i+j))
      ⟨u,fun _ hz => hz.1.le⟩ ⟨u-j,by omega,by rw [sub_add_cancel]; exact hm _⟩
  have h' : D (i+1+j) ≤ D (i+1) := by
    by_cases he : i+1 = u
    · rw [he]; exact hm _
    · by_contra! hh
      have := highest (i+1) ⟨by omega,hh.le⟩
      omega
  unfold D at h h'
  rw [show i+j+j=i+2*j by omega] at h
  rw [show i+1+j=i+j+1 by omega,show i+j+1+j=i+2*j+1 by omega] at h'
  exact ⟨i,by omega,by omega⟩

lemma center_even (j : ℤ) (hj : 1 ≤ j) (bj : 2*j < s)
    (he : ∀ i, (w.X (i+2*j)-w.X i)%2 = 0) : w.center j := by
  obtain ⟨i,hl,hu⟩ := w.downward j hj bj
  have h₁ := w.mono (show i+j-1 ≤ i+j by omega)
  have h₂ := w.mono (show i ≤ i+1 by omega)
  have h₃ := w.mono (show i+2*j ≤ i+2*j+1 by omega)
  have := he i
  exact ⟨i,(w.X (i+2*j)-w.X i)/2,by omega,by omega,by omega⟩

lemma paired_even (h : ∀ i, w.gap i % 2 = w.gap (i+1) % 2)
    (j : ℤ) (hj : 0 ≤ j) (i : ℤ) :
    (w.X (i+2*j)-w.X i)%2 = 0 := by
  have even (n : ℕ) : (w.X (i+2*n)-w.X i)%2 = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he := h (i+2*n+1)
      unfold gap at he
      simp only [add_sub_cancel_right] at he
      rw [Nat.cast_succ,show i+2*((n : ℤ)+1)=i+2*n+1+1 by omega]
      omega
  simpa only [Int.toNat_of_nonneg hj] using even j.toNat

theorem partner_endpoint (hs : s%2 = 1)
    (hc : ∀ j, 1 ≤ j → 2*j < s → w.center j) :
    (2*r+s-1)/2 ≤ w.partner.N := by
  have h := w.hs
  have := w.partner_bound (s/2) (by omega) (by omega)
    (fun j hj bj => hc j hj (by omega))
  omega

theorem parity_endpoint (hs : s%2 = 1)
    (h : ∀ i, w.gap i % 2 = w.gap (i+1) % 2) :
    (2*r+s-1)/2 ≤ w.partner.N := by
  apply w.partner_endpoint hs
  exact fun j hj bj => w.center_even j hj bj (w.paired_even h j (by omega))


/-- Distinct certificates may contribute on the same level j.
This also allows compensation for levels with no certificate. -/
theorem certificate_bound (C : Finset (ℤ × ℤ)) (hc : ∀ p ∈ C, w.certificate p.1 p.2) :
    r + (C.card : ℤ) ≤ w.partner.N := by
  let f := fun p : ℤ × ℤ => (p.2+p.1,p.2)
  let E := C.image f
  have hE : E ⊆ w.partner.pairs := by
    apply image_subset_iff.mpr
    exact fun p hp => (w.partner_edge _ _ (hc p hp)).1
  have hcard : E.card = C.card := by
    apply card_image_iff.mpr
    rintro ⟨j,k⟩ _ ⟨j',k'⟩ _ h
    simp only [f,Prod.mk.injEq] at h
    exact Prod.ext (by simp only; omega) h.2
  have small (p : ℤ × ℤ) (hp : w.partner.tag p ≤ r) : p ∉ E := by
    intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    have he : w.partner.tag (f q) = r+q.1 := (w.partner_edge _ _ (hc q hq)).2
    have := (hc q hq).1
    omega
  have hs := w.hs
  have bound : (Icc 0 r : Finset ℤ).card ≤ (w.partner.pairs \ E).card := by
    apply card_le_card_of_surjOn w.partner.tag
    intro x hx
    obtain ⟨hx,bx⟩ := mem_Icc.mp hx
    by_cases he : x%2 = 0
    · obtain ⟨p,hp,e⟩ := w.partner.low_tag (x/2) (by omega) (by omega)
      exact ⟨p,mem_sdiff.mpr ⟨hp,small p (by omega)⟩,by omega⟩
    · obtain ⟨p,hp,e⟩ := w.partner.high_tag w.partner_gap (by omega)
        (x/2) (by omega) (by omega)
      exact ⟨p,mem_sdiff.mpr ⟨hp,small p (by omega)⟩,by omega⟩
  have := card_sdiff_add_card_eq_card hE
  rw [Int.card_Icc] at bound
  have hr := w.hr
  unfold N
  omega


private lemma five_gaps (a b c d e : ℤ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ma : b ≤ a ∧ c ≤ a ∧ d ≤ a ∧ e ≤ a)
    (z : ℤ) (h₀ : (a+b)%2 = 0 → a+b = z) (h₁ : (b+c)%2 = 0 → b+c = z)
    (h₂ : (c+d)%2 = 0 → c+d = z) (h₃ : (d+e)%2 = 0 → d+e = z)
    (h₄ : (e+a)%2 = 0 → e+a = z) :
    ((a+b+c+d)%2 = 0 ∧ a ≤ b+c+d ∧ d ≤ a+b+c) ∨
    ((b+c+d+e)%2 = 0 ∧ b ≤ c+d+e ∧ e ≤ b+c+d) ∨
    ((c+d+e+a)%2 = 0 ∧ c ≤ d+e+a ∧ a ≤ c+d+e) ∨
    ((d+e+a+b)%2 = 0 ∧ d ≤ e+a+b ∧ b ≤ d+e+a) ∨
    ((e+a+b+c)%2 = 0 ∧ e ≤ a+b+c ∧ c ≤ e+a+b) := by

  by_cases h1 : (d+e+a+b)%2 = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,by omega,by omega⟩)))
  by_cases h2 : (e+a+b+c)%2 = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2,by omega,by omega⟩)))
  have hcd := h₂ (by omega)
  by_cases h3 : (a+b)%2 = 0
  · have hab := h₀ h3
    exact Or.inl ⟨by omega,by omega,by omega⟩
  by_cases h4 : (e+a)%2 = 0
  · have hea := h₄ h4
    exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
  have hbc := h₁ (by omega)
  have hde := h₃ (by omega)
  exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)


/-! ## Small numbers of excess zeros -/

lemma pair_even (hs : s%2 = 1) :
    ∃ i, (w.X (i+2) - w.X i)%2 = 0 := by
  by_contra! hn
  have odd (n : ℕ) : (w.X (2*(n : ℤ))-w.X 0)%2 = n%2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hn (2*n)
      rw [Nat.cast_succ,mul_add,mul_one]
      omega
  have ht := odd s.toNat
  have hp := w.periodic_mul 0 2
  rw [zero_add] at hp
  have := w.hs
  rw [Int.toNat_of_nonneg this.le] at ht
  omega

lemma pair_cert (hs : 2 < s) (i : ℤ) (he : (w.X (i+2) - w.X i)%2 = 0) :
    w.certificate 1 ((w.X (i+2) - w.X i)/2) := by
  have h := w.mono (show i ≤ i+2 by omega)
  refine ⟨le_rfl,by omega,i,?_⟩
  rw [show i+2*1=i+2 by omega,show i+1+1=i+2 by omega,add_sub_cancel_right]
  omega

lemma first_center (hs : s%2 = 1) (bs : 2 < s) : w.center 1 := by
  obtain ⟨i,h⟩ := w.pair_even hs
  obtain ⟨_,_,j,h'⟩ := w.pair_cert bs i h
  exact ⟨j,_,h'⟩

private def fourGood (a b c d : ℤ) : Prop :=
  (a+b+c+d)%2 = 0 ∧ a ≤ b+c+d ∧ d ≤ a+b+c

lemma four_center (i : ℤ)
    (h : fourGood (w.gap (i+1)) (w.gap (i+2)) (w.gap (i+3)) (w.gap (i+4))) :
    w.center 2 := by
  unfold fourGood gap at h
  rw [show i+4-1=i+3 by omega,show i+3-1=i+2 by omega,
    show i+2-1=i+1 by omega,add_sub_cancel_right] at h
  refine ⟨i,(w.X (i+4)-w.X i)/2,?_⟩
  rw [show i+2*2=i+4 by omega,show i+2-1=i+1 by omega,show i+2+1=i+3 by omega]
  omega

lemma five_center (hs : s = 5) (z : ℤ)
    (hu : ∀ i, (w.X (i+2)-w.X i)%2 = 0 → w.X (i+2)-w.X i = z) :
    w.center 2 := by
  obtain ⟨i,hmax⟩ := w.window_greatest 0
  simp only [window_zero] at hmax
  have h (j : ℤ) : (w.gap (j+1)+w.gap (j+2))%2 = 0 →
      w.gap (j+1)+w.gap (j+2) = z := by
    unfold gap
    rw [add_sub_cancel_right,show j+2-1=j+1 by omega]
    have := hu j
    omega
  have h₁ := h (i+1)
  have h₂ := h (i+2)
  have h₃ := h (i+3)
  have h₄ := h (i+4)
  have h6 : w.gap (i+6) = w.gap (i+1) := by rw [show i+6=i+1+s by omega,gap_shift]
  have h7 : w.gap (i+7) = w.gap (i+2) := by rw [show i+7=i+2+s by omega,gap_shift]
  have h8 : w.gap (i+8) = w.gap (i+3) := by rw [show i+8=i+3+s by omega,gap_shift]
  have mx (l : ℤ) : w.gap l ≤ w.gap (i+1) := by simpa using hmax (l-1)
  have hc := five_gaps (w.gap (i+1)) (w.gap (i+2)) (w.gap (i+3))
      (w.gap (i+4)) (w.gap (i+5)) (w.gap_bounds _).1 (w.gap_bounds _).1
      (w.gap_bounds _).1 (w.gap_bounds _).1 ⟨mx _,mx _,mx _,mx _⟩ z (h i)
      (by simpa only [add_assoc,Int.reduceAdd] using h₁) (by simpa only [add_assoc,Int.reduceAdd] using h₂)
      (by simpa only [add_assoc,Int.reduceAdd] using h₃) (by simpa only [add_assoc,Int.reduceAdd,h6] using h₄)
  rcases hc with u|u|u|u|u
  · exact w.four_center i u
  · apply w.four_center (i+1)
    simpa only [fourGood,add_assoc,Int.reduceAdd] using u
  · apply w.four_center (i+2)
    simpa only [fourGood,add_assoc,Int.reduceAdd,h6] using u
  · apply w.four_center (i+3)
    simpa only [fourGood,add_assoc,Int.reduceAdd,h6,h7] using u
  · apply w.four_center (i+4)
    simpa only [fourGood,add_assoc,Int.reduceAdd,h6,h7,h8] using u


/-- At most five excess zeros, with arbitrarily many isolated ones.
If level 2 has no witness, two distinct level-1 witnesses compensate. -/
theorem five_endpoint (hs : s%2 = 1) (bs : s ≤ 5) :
    (2*r+s-1)/2 ≤ w.partner.N := by
  have pos := w.hs
  by_cases he : s = 5
  · obtain ⟨i,hi⟩ := w.pair_even hs
    by_cases hu : ∀ l, (w.X (l+2)-w.X l)%2 = 0 →
        w.X (l+2)-w.X l = w.X (i+2)-w.X i
    · apply w.partner_endpoint hs
      intro j hj bj
      rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
      · exact w.first_center hs (by omega)
      · exact w.five_center he _ hu
    · push Not at hu
      obtain ⟨l,hl,hne⟩ := hu
      let a := (w.X (i+2)-w.X i)/2
      let b := (w.X (l+2)-w.X l)/2
      have ne : (1,a) ≠ ((1,b) : ℤ × ℤ) := by
        intro h
        have : a = b := congrArg Prod.snd h
        unfold a b at this
        omega
      have bound := w.certificate_bound {(1,a),(1,b)} (by
        intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl
        · exact w.pair_cert (by omega) i hi
        · exact w.pair_cert (by omega) l hl)
      rw [card_pair ne] at bound
      omega
  · apply w.partner_endpoint hs
    intro j hj bj
    rw [show j=1 by omega]
    exact w.first_center hs (by omega)

#print axioms two_in_row
#print axioms isolated_lower
#print axioms partner_bound
#print axioms partner_endpoint
#print axioms parity_endpoint
#print axioms certificate_bound
#print axioms five_endpoint


end Circle
end BinaryCircle
