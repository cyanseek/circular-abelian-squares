import Eleven

/-!
# The last row on the even side

Let the number of vertical letters be s = 2m, with m positive. The
number of horizontal letters is r. For odd r, the last row repeats
at least one column from a strictly earlier row. The last row is
itself an integer interval ending at floor(r/2) regardless of parity.
-/

namespace BinaryCircle
open Finset
namespace Circle

variable {r s : ℤ} (w : Circle r s)

theorem terminal_up {m x y : ℤ} (hs : s = 2*m)
    (hx : (x,m) ∈ w.pairs) (h : x ≤ y) (hy : 2*y ≤ r) :
    (y,m) ∈ w.pairs := by
  obtain ⟨a,_,b,c,t,i,p,q,u⟩ := (w.mem_pairs x m).mp hx
  unfold vertex at p u
  rw [← hs,show i+s-1=i-1+s by omega,w.periodic,w.periodic] at u
  refine (w.mem_pairs y m).mpr ⟨by omega,hy,b,c,t+x-y,i,?_,?_,?_⟩
  · unfold vertex
    omega
  · rw [show t+x-y+y=t+x by omega]
    exact q
  · unfold vertex
    rw [← hs,show i+s-1=i-1+s by omega,w.periodic,w.periodic]
    omega

theorem terminal_interval (m : ℤ) (hs : s = 2*m) :
    ∃ z, 0 ≤ z ∧ 2*z ≤ r ∧
      ∀ x, (x,m) ∈ w.pairs ↔ z ≤ x ∧ 2*x ≤ r := by
  have := w.hs
  obtain ⟨z,hz,least⟩ := Int.exists_least_of_bdd (P := fun x => (x,m) ∈ w.pairs)
    ⟨0,fun x hx => ((w.mem_pairs x m).mp hx).1⟩ (w.row m (by omega) (by omega))
  obtain ⟨a,b,_⟩ := (w.mem_pairs z m).mp hz
  refine ⟨z,a,b,fun x => ⟨fun h => ⟨least _ h,((w.mem_pairs x m).mp h).2.1⟩,
    fun h => w.terminal_up hs hz h.1 h.2⟩⟩

/-- The sums of the two complementary m-gap windows add to r.
Find a crossing from the smaller side to the larger side. -/
lemma half_crossing (m : ℤ) (hs : s = 2*m) (odd : r%2 = 1) :
    ∃ i, w.X (i+m) ≤ w.X i+r/2 ∧ w.X (i+1)+r/2+1 ≤ w.X (i+m+1) := by
  let small := fun i => w.X (i+m) ≤ w.X i+r/2
  have alt (i : ℤ) : small (i+m) ↔ ¬ small i := by
    unfold small
    rw [show i+m+m=i+s by omega,w.periodic]
    omega
  have init : ∃ j, small j := by
    by_cases h : small 0
    · exact ⟨0,h⟩
    · exact ⟨0+m,(alt 0).mpr h⟩
  obtain ⟨j,hj⟩ := init
  have := w.hs
  obtain ⟨k,⟨lo,hi⟩,least⟩ := Int.exists_least_of_bdd
    (P := fun k => j ≤ k ∧ ¬ small k)
    ⟨j,fun _ h => h.1⟩ ⟨j+m,by omega,fun h => (alt j).mp h hj⟩
  have ne : j ≠ k := fun h => hi (h ▸ hj)
  have prev : small (k-1) := by
    by_contra h
    have := least (k-1) ⟨by omega,h⟩
    omega
  refine ⟨k-1,prev,?_⟩
  unfold small at hi
  rw [sub_add_cancel,show k-1+m+1=k+m by omega]
  omega

/-- Move symmetrically to the nearest nonempty neighboring gap.
All intervening horizontal runs on both sides have length zero. -/
lemma neighbor (i m : ℤ) (hm : 1 ≤ m) (big : w.X (i+m) < w.X (i+m+1)) :
    ∃ h, 1 ≤ h ∧ h ≤ m ∧ w.X (i+h) = w.X (i+1) ∧
      w.X (i-h+1) = w.X i ∧ (w.X (i-h) < w.X i ∨ w.X (i+1) < w.X (i+h+1)) := by
  let moved := fun h => w.X (i-h) < w.X i ∨ w.X (i+1) < w.X (i+h+1)
  have endMoved : moved m :=
    Or.inr ((w.mono (show i+1 ≤ i+m by omega)).trans_lt big)
  obtain ⟨h,⟨a,b⟩,least⟩ := Int.exists_least_of_bdd (P := fun h => 0 ≤ h ∧ moved h)
    ⟨0,fun _ h => h.1⟩ ⟨m,by omega,endMoved⟩
  have hn : h ≠ 0 := by
    intro e
    subst h
    simp [moved] at b
  have prev : ¬ moved (h-1) := by
    intro p
    have := least (h-1) ⟨by omega,p⟩
    omega
  unfold moved at prev
  rw [show i-(h-1)=i-h+1 by omega,show i+(h-1)+1=i+h by omega] at prev
  have := w.mono (show i+1 ≤ i+h by omega)
  have := w.mono (show i-h+1 ≤ i by omega)
  exact ⟨h,by omega,least m ⟨by omega,endMoved⟩,by omega,by omega,b⟩


theorem crossing_repeat (m i : ℤ) (hs : s = 2*m) (odd : r%2 = 1)
    (lo : w.X (i+m) ≤ w.X i+r/2) (hi : w.X (i+1)+r/2+1 ≤ w.X (i+m+1)) :
    ∃ k, 0 ≤ k ∧ k < m ∧
      (r/2 - (w.X (i+1)-w.X i)/2,m) ∈ w.pairs ∧
      (r/2 - (w.X (i+1)-w.X i)/2,k) ∈ w.pairs := by
  have hm : 1 ≤ m := by have := w.hs; omega
  have mono := w.mono (show i ≤ i+1 by omega)
  obtain ⟨h,hh,bh,l,r',edge⟩ := w.neighbor i m hm (by omega)
  let x := r/2 - (w.X (i+1)-w.X i)/2
  let d := r - 2*x
  have gap := w.gap_i i
  have hx : 0 ≤ x := by unfold x; omega
  have bx : 2*x ≤ r := by unfold x; omega
  have dl : w.X (i+1)-w.X i ≤ d := by unfold d x; omega
  have du : d ≤ w.X (i+1)-w.X i+1 := by unfold d x; omega
  refine ⟨m-h,by omega,by omega,?_,?_⟩
  · let z := w.X i+r/2+d
    refine (w.mem_pairs x m).mpr ⟨hx,bx,by omega,by omega,z,i+m+1,?_,?_,?_⟩
    · unfold vertex z
      rw [add_sub_cancel_right]
      omega
    · have mid : w.vertex (z+x-r) (i+1) := by
        unfold vertex z
        rw [add_sub_cancel_right]
        unfold d at *
        omega
      rw [show i+m+1+m=i+1+s by omega,show z+x=z+x-r+r by omega]
      exact w.vertex_shift mid
    · have endv : w.vertex (z+2*x-r) (i+m+1) := by
        unfold vertex z
        rw [add_sub_cancel_right]
        unfold d at *
        omega
      rw [show i+m+1+2*m=i+m+1+s by omega,show z+2*x=z+2*x-r+r by omega]
      exact w.vertex_shift endv
  · have le := w.mono (show i-h ≤ i by omega)
    have ge := w.mono (show i+1 ≤ i+h+1 by omega)
    let z := max (w.X (i+1)) (w.X (i-h)+d)
    have z₁ : w.X (i+1) ≤ z := le_max_left _ _
    have z₂ : z ≤ w.X i + d := by unfold z; omega
    refine (w.mem_pairs x (m-h)).mpr ⟨hx,bx,by omega,by omega,z,i+h+1,?_,?_,?_⟩
    · unfold vertex
      rw [add_sub_cancel_right]
      unfold z at *
      omega
    · rw [show i+h+1+(m-h)=i+m+1 by omega]
      unfold vertex
      rw [add_sub_cancel_right]
      unfold d at *
      omega
    · have endv : w.vertex (z+2*x-r) (i-h+1) := by
        unfold vertex
        rw [add_sub_cancel_right]
        unfold z at *
        unfold d at *
        omega
      rw [show i+h+1+2*(m-h)=i-h+1+s by omega,show z+2*x=z+2*x-r+r by omega]
      exact w.vertex_shift endv

theorem terminal_overlap (m : ℤ) (hs : s = 2*m) (odd : r%2 = 1) :
    ∃ i, ∃ k, 0 ≤ k ∧ k < m ∧
      (r/2 - (w.X (i+1)-w.X i)/2,m) ∈ w.pairs ∧
      (r/2 - (w.X (i+1)-w.X i)/2,k) ∈ w.pairs := by
  obtain ⟨i,lo,hi⟩ := w.half_crossing m hs odd
  exact ⟨i,w.crossing_repeat m i hs odd lo hi⟩

theorem terminal_positive (m : ℤ) (hs : s = 2*m) (odd : r%2 = 1) :
    1 ≤ w.repeatCount m := by
  obtain ⟨i,k,_,bk,hx,hy⟩ := w.terminal_overlap m hs odd
  have := w.repeat_nonneg m
  by_contra h
  exact (w.no_repeats m).mp (by omega) _ ⟨hx,k,hy,bk⟩


/-! ## Quantitative consequences -/

def crossValue (m d : ℤ) : Prop :=
  ∃ i, w.X (i+m) ≤ w.X i+r/2 ∧ w.X (i+1)+r/2+1 ≤ w.X (i+m+1) ∧
    d = (w.X (i+1)-w.X i)/2

def evenValue (d : ℤ) : Prop := ∃ i, w.X (i+1)-w.X i = 2*d

theorem crossing_count (m : ℤ) (hs : s = 2*m) (odd : r%2 = 1)
    (D : Finset ℤ) (hd : ∀ d ∈ D, w.crossValue m d) :
    (D.card : ℤ) ≤ w.repeatCount m := by
  have h : D.card ≤ (w.newRepeats m).card := by
    apply card_le_card_of_injOn (fun d => (r/2-d,m))
    · intro d mem
      obtain ⟨i,lo,hi,eq⟩ := hd d mem
      obtain ⟨k,_,bk,hx,hy⟩ := w.crossing_repeat m i hs odd lo hi
      subst d
      exact (w.mem_new _ _).mpr ⟨hx,k,hy,bk⟩
    · intro a _ b _ eq
      have e : r/2-a = r/2-b := congrArg Prod.fst eq
      omega
  unfold repeatCount
  omega

theorem even_count (hs : 2 ≤ s)
    (E : Finset ℤ) (he : ∀ d ∈ E, w.evenValue d) :
    (E.card : ℤ) ≤ w.repeatCount 1 := by
  have h : E.card ≤ (w.newRepeats 1).card := by
    apply card_le_card_of_injOn (fun d => (d,(1:ℤ)))
    · intro d mem
      obtain ⟨i,e⟩ := he d mem
      have nonneg : 0 ≤ d := by have := w.mono (show i ≤ i+1 by omega); omega
      have bound : 2*d ≤ r := by have := w.gap_i i; omega
      apply (w.mem_new 1 d).mpr
      refine ⟨(w.fits_iff 1 d (by omega) hs).mp ⟨i-1,?_⟩,0,
        (w.fits_iff 0 d (by omega) (by omega)).mp ⟨i,?_⟩,by omega⟩
      · unfold first last
        rw [ite_eq_right (by omega : (1 : ℤ) ≠ 0),ite_eq_right (by omega : (1 : ℤ) ≠ 0)]
        rw [mul_one,show i-1+2+1=i+2 by omega,show i-1+2=i+1 by omega,sub_add_cancel]
        have := w.mono (show i-1 ≤ i by omega)
        have := w.mono (show i+1 ≤ i+2 by omega)
        omega
      · unfold first last
        rw [ite_eq_left rfl,ite_eq_left rfl]
        omega
    · intro a _ b _ eq
      exact congrArg Prod.fst eq
  unfold repeatCount
  omega

lemma grows_repeats {i j : ℤ} (h : i ≤ j) :
    (w.repeats i).card ≤ (w.repeats j).card := by
  apply card_le_card
  rintro ⟨x,k⟩ hx
  obtain ⟨a,b,e⟩ := (w.mem_repeats i x k).mp hx
  exact (w.mem_repeats j x k).mpr ⟨a,b.trans h,e⟩

theorem boundary_count (m : ℤ) (hm : 2 ≤ m) (hs : s = 2*m) (odd : r%2 = 1)
    (D E : Finset ℤ) (hd : ∀ d ∈ D, w.crossValue m d) (he : ∀ d ∈ E, w.evenValue d) :
    r/2 + max 1 (D.card : ℤ) + max 1 (E.card : ℤ) ≤ w.N := by
  have top := w.terminal_positive m hs odd
  have low := w.first_positive (by omega) (by omega)
  have hD := w.crossing_count m hs odd D hd
  have hE := w.even_count (by omega) E he
  have ht := w.count_step m
  have hl := w.count_step 1
  have mid := w.grows_repeats (show 1 ≤ m-1 by omega)
  rw [w.repeats_identity,show s/2 = m by omega]
  omega


/-! ## Walks of centered windows -/

/-- A window of 2k+1 gaps uses the row label k+1, with links allowed
in either direction. Coordinates are on the integer lift of the circle. -/
inductive CenterWalk (w : Circle r s) (A : Finset ℤ) : ℤ → ℤ → Prop
  | stationary (i : ℤ) : CenterWalk w A i i
  | edge {i k : ℤ} (hk : 0 ≤ k) (bk : 2*(k+1) ≤ s)
      (mem : k+1 ∈ A) (h : w.centered i k) : CenterWalk w A i (i+2*k+1)
  | reverse {i j : ℤ} (p : CenterWalk w A i j) : CenterWalk w A j i
  | join {i j l : ℤ} (p : CenterWalk w A i j) (q : CenterWalk w A j l) :
      CenterWalk w A i l

lemma same_color (A : Finset ℤ) (zero : ∀ j ∈ A, 2*j ≤ s → w.repeatCount j = 0)
    {i j : ℤ} (path : w.CenterWalk A i j) :
    (w.X j - j - (w.X i - i))%2 = 0 := by
  induction path with
  | stationary => omega
  | @edge i k hk bk mem h =>
    have ne : (w.X (i+2*k+1)-w.X i)%2 ≠ 0 := by
      intro even
      have fail := w.zero_forces_off i k hk bk (zero _ mem bk) even
      unfold offCenter at fail
      unfold centered at h
      dsimp only at fail
      omega
    omega
  | reverse _ ih => omega
  | join _ _ ih jh => omega

theorem walk_hit (A : Finset ℤ) (odd : (r+s)%2 = 1)
    (i t : ℤ) (ht : t%2 = 1) (path : w.CenterWalk A i (i+t*s)) :
    ∃ p ∈ w.repeats (s/2), p.2 ∈ A := by
  by_contra fail
  have zero (j : ℤ) (hj : j ∈ A) (bj : 2*j ≤ s) : w.repeatCount j = 0 := by
    apply (w.no_repeats j).mpr
    rintro x ⟨a,b⟩
    exact fail ⟨(x,j),(w.mem_repeats (s/2) x j).mpr ⟨a,by omega,b⟩,hj⟩
  have color := w.same_color A zero path
  rw [w.periodic_mul] at color
  have hit : (t*(r-s))%2 = 1 := by
    rw [Int.mul_emod,ht,one_mul]
    omega
  rw [mul_sub] at hit
  omega

def winds (A : Finset ℤ) : Prop := ∃ i t, t%2 = 1 ∧ w.CenterWalk A i (i+t*s)

/-- Distinct walks need only be disjoint in their sets of row labels.
There is no restriction on how often the walks visit the same vertices. -/
theorem walk_injection (F : Finset (Finset ℤ))
    (dis : ∀ A ∈ F, ∀ B ∈ F, ∀ k ∈ A, k ∈ B → A = B)
    (walks : ∀ A ∈ F, w.winds A) (odd : (r+s)%2 = 1)
    (G : Finset (ℤ × ℤ))
    (keep : ∀ A ∈ F, ∀ p ∈ w.repeats (s/2), p.2 ∈ A → p ∈ G) :
    F.card ≤ G.card := by
  classical
  have hit (A : Finset ℤ) (h : A ∈ F) : ∃ p ∈ G, p.2 ∈ A := by
    obtain ⟨i,t,ht,path⟩ := walks A h
    obtain ⟨p,hp,mem⟩ := w.walk_hit A odd i t ht path
    exact ⟨p,keep _ h p hp mem,mem⟩
  let pick := fun A => if h : A ∈ F then (hit A h).choose else ((0,0) : ℤ × ℤ)
  have good (A : Finset ℤ) (h : A ∈ F) : pick A ∈ G ∧ (pick A).2 ∈ A := by
    simp only [pick,dite_eq_left h]
    exact (hit A h).choose_spec
  apply card_le_card_of_injOn pick
  · exact fun A h => (good A h).1
  · intro A ha B hb eq
    apply dis A ha B hb (pick A).2 (good A ha).2
    rw [eq]
    exact (good B hb).2

theorem walk_count (F : Finset (Finset ℤ))
    (dis : ∀ A ∈ F, ∀ B ∈ F, ∀ k ∈ A, k ∈ B → A = B)
    (walks : ∀ A ∈ F, w.winds A) (odd : (r+s)%2 = 1) :
    r/2 + (F.card : ℤ) ≤ w.N := by
  have := w.walk_injection F dis walks odd (w.repeats (s/2)) (fun _ _ _ h _ => h)
  rw [w.repeats_identity]
  omega


theorem packed_count (m : ℤ) (hm : 2 ≤ m) (hs : s = 2*m) (odd : r%2 = 1)
    (D E : Finset ℤ) (hd : ∀ d ∈ D, w.crossValue m d) (he : ∀ d ∈ E, w.evenValue d)
    (F : Finset (Finset ℤ))
    (inside : ∀ A ∈ F, ∀ k ∈ A, 2 ≤ k ∧ k < m)
    (dis : ∀ A ∈ F, ∀ B ∈ F, ∀ k ∈ A, k ∈ B → A = B)
    (walks : ∀ A ∈ F, w.winds A) :
    r/2 + max 1 (D.card : ℤ) + max 1 (E.card : ℤ) + F.card ≤ w.N := by
  have top := w.terminal_positive m hs odd
  have low := w.first_positive (by omega) (by omega)
  have hD := w.crossing_count m hs odd D hd
  have hE := w.even_count (by omega) E he
  have ht := w.count_step m
  have hl := w.count_step 1
  have sub : w.repeats 1 ⊆ w.repeats (m-1) := by
    rintro ⟨x,k⟩ h
    obtain ⟨a,b,e⟩ := (w.mem_repeats 1 x k).mp h
    exact (w.mem_repeats (m-1) x k).mpr ⟨a,by omega,e⟩
  have mid : F.card ≤ (w.repeats (m-1) \ w.repeats 1).card := by
    apply w.walk_injection F dis walks (by omega)
    rintro A ha ⟨x,k⟩ hp hk
    obtain ⟨a,_,e⟩ := (w.mem_repeats (s/2) x k).mp hp
    obtain ⟨l,u⟩ := inside A ha k hk
    refine mem_sdiff.mpr ⟨(w.mem_repeats (m-1) x k).mpr ⟨a,by omega,e⟩,?_⟩
    intro hn
    have := ((w.mem_repeats 1 x k).mp hn).2.1
    omega
  have := card_sdiff_add_card_eq_card sub
  rw [w.repeats_identity,show s/2 = m by omega]
  omega


theorem packed_endpoint (m : ℤ) (hm : 2 ≤ m) (hs : s = 2*m) (odd : r%2 = 1)
    (D E : Finset ℤ) (hd : ∀ d ∈ D, w.crossValue m d) (he : ∀ d ∈ E, w.evenValue d)
    (F : Finset (Finset ℤ))
    (inside : ∀ A ∈ F, ∀ k ∈ A, 2 ≤ k ∧ k < m)
    (dis : ∀ A ∈ F, ∀ B ∈ F, ∀ k ∈ A, k ∈ B → A = B)
    (walks : ∀ A ∈ F, w.winds A)
    (enough : m ≤ (D.card : ℤ) + E.card + F.card) :
    (r+s-1)/2 ≤ w.N := by
  have := w.packed_count m hm hs odd D E hd he F inside dis walks
  omega

/-- Opposite gaps differ by one, with the sign alternating. -/
def alternatingPairs (m : ℤ) : Prop :=
  ∀ i, w.X (i+m+1)-w.X (i+m) = w.X (i+1)-w.X i + (1 - 2*(i%2))

lemma paired_sums (m : ℤ) (hm : 0 ≤ m) (om : m%2 = 1)
    (hs : s = 2*m) (pat : w.alternatingPairs m) (i : ℤ) :
    2*(w.X (i+m)-w.X i) = r - 1 + 2*(i%2) := by
  let f := fun j => w.X (j+m) - w.X j - (j%2)
  have inc (j : ℤ) : f (j+1) = f j := by
    have := pat j
    unfold f
    rw [show j+1+m=j+m+1 by omega]
    omega
  have perm (n : ℕ) : f (i+n) = f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,inc,ih]
  have h := perm m.toNat
  rw [Int.toNat_of_nonneg hm] at h
  unfold f at h
  rw [show i+m+m=i+s by omega,w.periodic] at h
  omega

theorem paired_strict (m : ℤ) (hm : 3 ≤ m) (om : m%2 = 1)
    (hs : s = 2*m) (pat : w.alternatingPairs m)
    (T : Finset ℤ) (values : ∀ d ∈ T, ∃ i : ℤ, i%2 = 0 ∧ w.X (i+1)-w.X i = 2*d)
    (enough : m ≤ 2*(T.card : ℤ)) :
    (r+s-1)/2 + 1 ≤ w.N := by
  have odd : r%2 = 1 := by
    have := w.paired_sums m (by omega) om hs pat 0
    omega
  have hd (d : ℤ) (mem : d ∈ T) : w.crossValue m d := by
    obtain ⟨i,e,g⟩ := values d mem
    have := w.paired_sums m (by omega) om hs pat i
    have h := w.paired_sums m (by omega) om hs pat (i+1)
    rw [show i+1+m=i+m+1 by omega] at h
    exact ⟨i,by omega,by omega,by omega⟩
  have he (d : ℤ) (mem : d ∈ T) : w.evenValue d := by
    obtain ⟨i,_,g⟩ := values d mem
    exact ⟨i,g⟩
  have := w.boundary_count m (by omega) hs odd T T hd he
  omega

#print axioms terminal_interval
#print axioms half_crossing
#print axioms neighbor
#print axioms terminal_overlap
#print axioms terminal_positive
#print axioms crossing_repeat
#print axioms crossing_count
#print axioms even_count
#print axioms boundary_count
#print axioms same_color
#print axioms walk_hit
#print axioms walk_count
#print axioms packed_count
#print axioms packed_endpoint
#print axioms paired_sums
#print axioms paired_strict

end Circle
end BinaryCircle
