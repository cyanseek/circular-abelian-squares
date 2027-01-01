import IsolatedLetters

/-!
# Coprime changes of stride and abelian-square types

A prefix-count function has integer increments in {0,1}. When sampling
it at a new stride and subtracting a linear function preserves this
property, the total type count is invariant for any stride coprime to
the period.
-/

namespace BinaryCircle
open Finset

structure Prefix (n r : ℤ) where
  P : ℤ → ℤ
  edge : ∀ i, 0 ≤ P (i+1) - P i ∧ P (i+1) - P i ≤ 1
  period : ∀ i, P (i+n) = P i + r
  hn : 0 < n

namespace Prefix

variable {n r s : ℤ} (u : Prefix n r) (v : Prefix n s)


lemma shift (i m : ℤ) : u.P (i+m*n) = u.P i + m*r := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_mul,one_mul,← add_assoc,period,ih,add_mul,one_mul]
    omega
  | pred m ih =>
    have h := u.period (i + (-(m : ℤ)-1)*n)
    rw [sub_mul,one_mul,show i+(-(m : ℤ)*n-n)+n = i+ -(m : ℤ)*n by omega,ih] at h
    rw [sub_mul,one_mul,sub_mul,one_mul]
    omega

def occurs (h x : ℤ) : Prop :=
  ∃ i : ℤ, u.P (i+h) = u.P i+x ∧ u.P (i+2*h) = u.P i+2*x

lemma bounds {h x : ℤ} (h₀ : 0 ≤ h) (hx : u.occurs h x) : 0 ≤ x ∧ x ≤ h := by
  obtain ⟨i,hi,_⟩ := hx
  have aux (m : ℕ) : u.P i ≤ u.P (i+m) ∧ u.P (i+m) ≤ u.P i+m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,← add_assoc,← add_assoc]
      have := u.edge (i+m)
      omega
  have := aux h.toNat
  rw [Int.toNat_of_nonneg h₀] at this
  omega

lemma occ_shift {h x : ℤ} (hx : u.occurs h x) (m : ℤ) :
    u.occurs (h+m*n) (x+m*r) := by
  obtain ⟨i,hi,hii⟩ := hx
  refine ⟨i,?_,?_⟩
  · rw [← add_assoc,shift,hi,add_assoc]
  · rw [show i+2*(h+m*n) = i+2*h+2*m*n by ring,shift,hii]
    ring

lemma occ_reverse {h x : ℤ} (hx : u.occurs h x) : u.occurs (-h) (-x) := by
  obtain ⟨i,hi,hii⟩ := hx
  refine ⟨i+2*h,?_,?_⟩
  · rw [show i+2*h+ -h=i+h by omega,hi,hii]
    omega
  · rw [show i+2*h+2*(-h)=i by omega,hii]
    omega

lemma opp {h x : ℤ} (hx : u.occurs h x) : u.occurs (n-h) (r-x) := by
  have hp := u.occ_shift (u.occ_reverse hx) 1
  rwa [show -h+1*n=n-h by omega,show -x+1*r=r-x by omega] at hp

noncomputable def full : Finset (ℤ × ℤ) := by
  classical
  exact (Ico 0 n ×ˢ Ico 0 n).filter (fun p => u.occurs p.1 p.2)

noncomputable def small : Finset (ℤ × ℤ) :=
  u.full.filter (fun p => 2*p.1 < n)

noncomputable def valid : Finset (ℤ × ℤ) :=
  u.full.filter (fun p => 2*p.1 ≤ n)

noncomputable def count : ℤ := (u.valid.card : ℤ) - 1

lemma full_iff (h x : ℤ) :
    (h,x) ∈ u.full ↔ 0 ≤ h ∧ h < n ∧ u.occurs h x := by
  classical
  simp only [full,mem_filter,mem_product,mem_Ico]
  exact ⟨fun ⟨⟨hh,_⟩,hx⟩ => ⟨hh.1,hh.2,hx⟩, fun ⟨h₀,b,hx⟩ =>
    ⟨⟨⟨h₀,b⟩,by have := u.bounds h₀ hx; omega⟩,hx⟩⟩

lemma small_iff (h x : ℤ) :
    (h,x) ∈ u.small ↔ 0 ≤ h ∧ 2*h < n ∧ u.occurs h x := by
  rw [small,mem_filter,full_iff]
  exact ⟨fun ⟨⟨h₀,_,hx⟩,b⟩ => ⟨h₀,b,hx⟩,fun ⟨h₀,b,hx⟩ => ⟨⟨h₀,by omega,hx⟩,b⟩⟩

lemma valid_iff (h x : ℤ) :
    (h,x) ∈ u.valid ↔ 0 ≤ h ∧ 2*h ≤ n ∧ u.occurs h x := by
  rw [valid,mem_filter,full_iff]
  have := u.hn
  exact ⟨fun ⟨⟨h₀,_,hx⟩,b⟩ => ⟨h₀,b,hx⟩,fun ⟨h₀,b,hx⟩ => ⟨⟨h₀,by omega,hx⟩,b⟩⟩

lemma small_zero : (0,0) ∈ u.small := by
  rw [small_iff]
  refine ⟨le_rfl,?_,?_⟩
  · simpa using u.hn
  · exact ⟨0,by simp⟩

noncomputable def large : Finset (ℤ × ℤ) := u.full.filter (fun p => ¬ 2*p.1 ≤ n)

lemma large_iff (h x : ℤ) : (h,x) ∈ u.large ↔ 0 ≤ h ∧ h < n ∧ u.occurs h x ∧ n < 2*h := by
  rw [large,mem_filter,u.full_iff]
  exact ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,c,lt_of_not_ge d⟩,
    fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,not_le_of_gt d⟩⟩

lemma large_card :
    (u.small.erase (0,0)).card = u.large.card := by
  refine card_bij' (fun p _ => (n-p.1,r-p.2)) (fun p _ => (n-p.1,r-p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨h,x⟩ hp
    obtain ⟨ne,m⟩ := mem_erase.mp hp
    obtain ⟨h₀,b,hx⟩ := (u.small_iff h x).mp m
    have hpos : 0 < h := by
      have := u.bounds h₀ hx
      simp only [ne_eq,Prod.mk.injEq] at ne
      omega
    exact (u.large_iff (n-h) (r-x)).mpr ⟨by omega,by omega,u.opp hx,by omega⟩
  · rintro ⟨h,x⟩ hp
    obtain ⟨h₀,b,hx,hb⟩ := (u.large_iff h x).mp hp
    change (n-h,r-x) ∈ u.small.erase (0,0)
    refine mem_erase.mpr ⟨?_,(u.small_iff (n-h) (r-x)).mpr ⟨by omega,by omega,u.opp hx⟩⟩
    simp only [ne_eq,Prod.mk.injEq]
    omega
  · rintro ⟨h,x⟩ _
    change (n-(n-h),r-(r-x)) = (h,x)
    simp
  · rintro ⟨h,x⟩ _
    change (n-(n-h),r-(r-x)) = (h,x)
    simp


lemma compare_cutoffs :
    u.small.card ≤ u.valid.card ∧ u.valid.card ≤ u.small.card + 1 := by
  have a : u.small ⊆ u.valid := by
    rintro ⟨h,x⟩ hp
    obtain ⟨h₀,b,hx⟩ := (u.small_iff _ _).mp hp
    exact (u.valid_iff _ _).mpr ⟨h₀,b.le,hx⟩
  have b : u.valid ⊆ insert (n/2,r/2) u.small := by
    rintro ⟨h,x⟩ hp
    obtain ⟨h₀,b,hx⟩ := (u.valid_iff _ _).mp hp
    rcases b.eq_or_lt with he|hb
    · obtain ⟨i,_,h₂⟩ := hx
      rw [he,u.period] at h₂
      exact mem_insert.mpr (Or.inl (Prod.ext (by simp only; omega) (by simp only; omega)))
    · exact mem_insert.mpr (Or.inr ((u.small_iff _ _).mpr ⟨h₀,hb,hx⟩))
  exact ⟨card_le_card a,(card_le_card b).trans (card_insert_le _ _)⟩

/-- A middle type, when present, is fixed by reversing the two halves.
Thus the integer part of half the number of signed pairs works for both
even and odd lengths. -/
theorem full_card : (u.full.card : ℤ)/2 = u.count := by
  have part := card_filter_add_card_filter_not (s := u.full) (fun p => 2*p.1 ≤ n)
  change u.valid.card + u.large.card = u.full.card at part
  have h := card_erase_of_mem u.small_zero
  have h₁ := u.large_card
  have h₂ := card_pos.mpr ⟨_,u.small_zero⟩
  have h₃ := u.compare_cutoffs
  unfold count
  omega


/-- Re-indexing at stride q. The hypothesis states the concrete prefix
relation, including the subtraction of a fixed baseline b per step. -/
def byStride (q b : ℤ) : Prop := ∀ i, v.P i = u.P (q*i) - b*i

lemma transported {q b h x : ℤ} (rel : u.byStride v q b) (hx : v.occurs h x) :
    u.occurs (q*h) (x+b*h) := by
  obtain ⟨i,hi,hii⟩ := hx
  unfold byStride at rel
  simp only [rel,mul_add] at hi hii
  refine ⟨q*i,by linarith,?_⟩
  rw [show 2*(q*h)=q*(2*h) by ring]
  linarith

def transfer (n r q b : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((q*p.1)%n,p.2+b*p.1-((q*p.1)/n)*r)

lemma transfer_mem {q b : ℤ} (rel : u.byStride v q b) {p : ℤ × ℤ}
    (hp : p ∈ v.full) : transfer n r q b p ∈ u.full := by
  obtain ⟨h,x⟩ := p
  obtain ⟨_,_,hx⟩ := (v.full_iff _ _).mp hp
  have h' := u.occ_shift (u.transported v rel hx) (-((q*h)/n))
  rw [neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg] at h'
  rw [show q*h - q*h/n*n = q*h%n by
    rw [mul_comm (q*h/n) n]; have := Int.emod_add_mul_ediv (q*h) n; omega] at h'
  exact (u.full_iff _ _).mpr ⟨Int.emod_nonneg _ u.hn.ne',Int.emod_lt_of_pos _ u.hn,h'⟩

private lemma recover {q d c : ℤ} (_hn : 0 < n) (inv : q*d = 1+c*n)
    (h : ℤ) (hh : 0 ≤ h) (bh : h < n) : (d*((q*h)%n))%n = h := by
  have he : d*((q*h)%n) = h+(c*h-d*((q*h)/n))*n := by
    rw [show (q*h)%n=q*h-n*((q*h)/n) by have := Int.emod_add_mul_ediv (q*h) n; omega]
    calc
      _ = (q*d)*h-d*((q*h)/n)*n := by ring
      _ = _ := by rw [inv]; ring
  rw [he,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hh bh]

lemma stride_le {q b d c : ℤ} (rel : u.byStride v q b) (inv : q*d = 1+c*n) :
    v.full.card ≤ u.full.card := by
  apply card_le_card_of_injOn (transfer n r q b)
  · exact fun _ hp => u.transfer_mem v rel hp
  · rintro ⟨h,x⟩ hp ⟨h',x'⟩ hp' e
    obtain ⟨hh,bh,_⟩ := (v.full_iff _ _).mp hp
    obtain ⟨hh',bh',_⟩ := (v.full_iff _ _).mp hp'
    simp only [transfer,Prod.mk.injEq] at e
    have eq : h = h' := by
      rw [← recover u.hn inv h hh bh, e.1, recover u.hn inv h' hh' bh']
    subst h'
    exact Prod.ext rfl (by simp only; omega)


theorem inverse {q b d c : ℤ} (rel : u.byStride v q b) (inv : q*d = 1+c*n) :
    v.byStride u d (c*r-b*d) := by
  intro i
  rw [rel,show q*(d*i) = i + (c*i)*n by rw [← mul_assoc,inv]; ring,u.shift]
  ring

/-- The complete count of abelian-square types is
unchanged by sampling the prefix path at any invertible stride and
subtracting a linear baseline, whenever the result is binary. -/
theorem invariant {q b d c : ℤ}
    (rel : u.byStride v q b) (inv : q*d = 1+c*n) : u.count = v.count := by
  have h₁ := u.stride_le v rel inv
  have h₂ := v.stride_le u (u.inverse v rel inv)
    (show d*q=1+c*n by rw [mul_comm d q,inv])
  have hc := u.full_card
  have hc' := v.full_card
  omega

/-- A direct construction from the q-step count condition. -/
def blocks (q b : ℤ)
    (condition : ∀ i, b ≤ u.P (i+q) - u.P i ∧ u.P (i+q) - u.P i ≤ b+1) :
    Prefix n (q*r-b*n) where
  P i := u.P (q*i) - b*i
  hn := u.hn
  edge := by
    intro i
    simp only [mul_add,mul_one]
    have := condition (q*i)
    omega
  period := by
    intro i
    rw [mul_add,u.shift]
    ring

theorem blocks_count (q b : ℤ) {d c : ℤ}
    (inv : q*d = 1+c*n)
    (condition : ∀ i, b ≤ u.P (i+q) - u.P i ∧ u.P (i+q) - u.P i ≤ b+1) :
    (u.blocks q b condition).count = u.count :=
  (u.invariant (u.blocks q b condition) (q := q) (b := b) (fun _ => rfl) inv).symm


end Prefix

namespace Circle
variable {n r s : ℤ} (w : Circle r s)

lemma at_time (t : ℤ) : ∃ x, w.vertex x (t-x) := by
  have low (i : ℤ) (hi : t ≤ w.X i+i) : min 0 (t-w.X 0) ≤ i := by
    rcases le_total i 0 with h|h
    · have := w.mono h
      omega
    · omega
  let m := max 0 (t-w.X 0)
  have hm : 0 ≤ m ∧ t-w.X 0 ≤ m := by unfold m; omega
  obtain ⟨i,hi,least⟩ :=
    Int.exists_least_of_bdd (P := fun i => t ≤ w.X i+i)
      ⟨_,low⟩ ⟨m,by have := w.mono hm.1; omega⟩
  have hh : w.X (i-1)+(i-1) < t := by
    by_contra! h
    have := least _ h
    omega
  refine ⟨t-i,?_⟩
  rw [show t-(t-i)=i by omega]
  exact ⟨by omega,by omega⟩

noncomputable def pos (t : ℤ) : ℤ := (w.at_time t).choose

lemma pos_vertex (t : ℤ) : w.vertex (w.pos t) (t-w.pos t) :=
  (w.at_time t).choose_spec

lemma pos_eq (t x : ℤ) : w.pos t = x ↔ w.vertex x (t-x) := by
  constructor
  · rintro rfl
    exact w.pos_vertex t
  · intro h
    have := w.vertex_time (w.pos_vertex t) h (by omega)
    have := w.vertex_time h (w.pos_vertex t) (by omega)
    omega

noncomputable def read (n : ℤ) (hn : n = r+s) : Prefix n r where
  P := w.pos
  hn := by have := w.hr; have := w.hs; omega
  edge := by
    intro i
    have h := w.vertex_time (w.pos_vertex i) (w.pos_vertex (i+1)) (by omega)
    omega
  period := by
    intro i
    rw [w.pos_eq,show i+n-(w.pos i+r)=i-w.pos i+s by omega]
    exact w.vertex_shift (w.pos_vertex i)

lemma read_occurs (hn : n = r+s) (h x : ℤ) :
    (w.read n hn).occurs h x ↔ w.step x (h-x) := by
  constructor
  · rintro ⟨i,h₁,h₂⟩
    change w.pos (i+h) = w.pos i+x at h₁
    change w.pos (i+2*h) = w.pos i+2*x at h₂
    rw [w.pos_eq,show i+h-(w.pos i+x)=i-w.pos i+(h-x) by omega] at h₁
    rw [w.pos_eq,show i+2*h-(w.pos i+2*x)=i-w.pos i+2*(h-x) by omega] at h₂
    exact ⟨_,_,w.pos_vertex i,h₁,h₂⟩
  · rintro ⟨u,v,h₀,h₁,h₂⟩
    refine ⟨u+v,?_⟩
    change w.pos (u+v+h) = w.pos (u+v)+x ∧ w.pos (u+v+2*h) = w.pos (u+v)+2*x
    have he : w.pos (u+v) = u := (w.pos_eq _ _).mpr (by simpa using h₀)
    rw [he,w.pos_eq,w.pos_eq,show u+v+h-(u+x)=v+(h-x) by omega,
      show u+v+2*h-(u+2*x)=v+2*(h-x) by omega]
    exact ⟨h₁,h₂⟩

lemma read_valid (hn : n = r+s) (h x : ℤ) :
    (h,x) ∈ (w.read n hn).valid ↔ (x,h-x) ∈ w.pairs := by
  rw [Prefix.valid_iff,mem_iff_half_length]
  constructor
  · rintro ⟨h₀,b,hx⟩
    have := (w.read n hn).bounds h₀ hx
    exact ⟨by omega,by omega,by omega,(w.read_occurs hn h x).mp hx⟩
  · rintro ⟨h₀,h₁,h₂,hx⟩
    exact ⟨by omega,by omega,(w.read_occurs hn h x).mpr hx⟩

theorem read_count (hn : n = r+s) :
    (w.read n hn).count = w.N := by
  have hc : (w.read n hn).valid.card = w.pairs.card := by
    refine card_bij' (fun p _ => (p.2,p.1-p.2)) (fun p _ => (p.1+p.2,p.1)) ?_ ?_ ?_ ?_
    · exact fun ⟨h,x⟩ hp => (w.read_valid hn h x).mp hp
    · rintro ⟨x,y⟩ hp
      exact (w.read_valid hn (x+y) x).mpr (by simpa using hp)
    · rintro ⟨h,x⟩ _
      change (x+(h-x),x) = (h,x)
      simp
    · rintro ⟨x,y⟩ _
      change (x,x+y-x) = (x,y)
      simp
  unfold Prefix.count N
  rw [hc]


/-! ## Pairing and stride two -/

/-- The compressed gaps are paired in a walk of stride two. -/
def strideTwo : Circle (2*r) s where
  X i := w.X (2*i+1)
  mono := by
    intro i j h
    exact w.mono (by omega)
  periodic := by
    intro i
    rw [show 2*(i+s)+1=2*i+1+2*s by ring,w.periodic_mul]
  hr := by have := w.hr; omega
  hs := w.hs

lemma stride_gap (i : ℤ) :
    w.strideTwo.gap i = w.gap (2*i) + w.gap (2*i+1) := by
  unfold gap
  change w.X (2*i+1) - w.X (2*(i-1)+1) = _
  rw [show 2*(i-1)+1 = 2*i-1 by omega,add_sub_cancel_right]
  omega

lemma stride_vertex (i x : ℤ) :
    w.strideTwo.vertex x (i-x) ↔ w.partner.swap.vertex x (2*i-x) := by
  rw [swap_vertex, show 2*i-x=x+2*(i-x) by omega,w.partner_vertex]
  change w.X (2*(i-x-1)+1) ≤ x ∧ x ≤ w.X (2*(i-x)+1) ↔ _
  rw [show 2*(i-x-1)+1=2*(i-x)-1 by omega]

lemma stride_pos (i : ℤ) : w.strideTwo.pos i = w.partner.swap.pos (2*i) :=
  (w.strideTwo.pos_eq _ _).mpr
    ((w.stride_vertex _ _).mpr (w.partner.swap.pos_vertex (2*i)))

private lemma exchange_count : w.swap.N = w.N := by
  have hc : w.swap.pairs.card = w.pairs.card := by
    refine card_bij' (fun p _ => (p.2,p.1)) (fun p _ => (p.2,p.1)) ?_ ?_ ?_ ?_
    · exact fun ⟨y,x⟩ hp => (w.swap_mem x y).mp hp
    · exact fun ⟨x,y⟩ hp => (w.swap_mem x y).mpr hp
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  unfold N
  rw [hc]

theorem stride_count (hs : s%2 = 1) : w.partner.N = w.strideTwo.N := by
  let n := 2*r+s
  have odd : n%2 = 1 := by unfold n; omega
  have h₁ : n = r+(r+s) := by unfold n; omega
  have h₂ : n = 2*r+s := rfl
  let u := w.partner.swap.read n h₁
  let v := w.strideTwo.read n h₂
  have relation : u.byStride v 2 0 := by
    intro i
    change w.strideTwo.pos i = w.partner.swap.pos (2*i) - 0*i
    rw [zero_mul,sub_zero,w.stride_pos]
  have inv : 2*((n+1)/2) = 1+1*n := by omega
  have h : u.count = v.count := u.invariant v relation inv
  unfold u v at h
  rw [read_count _ h₁,read_count _ h₂,exchange_count] at h
  exact h

/-- A transfer of the arbitrary-large-gaps theorem to the distribution
of partners between consecutive excess zeros. -/
theorem paired_sparse (hs : s%2 = 1)
    (wide : ∀ i, 6*(s/2) ≤ w.gap i + w.gap (i+1)) :
    (2*r+s-1)/2 ≤ w.partner.N := by
  rw [w.stride_count hs]
  apply w.strideTwo.sparse_endpoint (by omega)
  intro i
  rw [w.stride_gap]
  exact wide (2*i)

#print axioms Prefix.full_card
#print axioms Prefix.invariant
#print axioms Prefix.blocks_count
#print axioms read_count
#print axioms stride_count
#print axioms paired_sparse

end Circle
end BinaryCircle
