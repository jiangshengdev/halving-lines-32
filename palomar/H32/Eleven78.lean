module
public import Sharp.W11Combine
@[expose] public section

/-! An 11-label path with five forbidden centers. Adapt the suffix argument
of Sharp.W11Path, keeping all moves at noncentral indices on each face. -/
namespace H30.Cert.W11
open H30.Finite
variable {h g a b n : Nat} {v w : List Nat}
variable {P Q : Plane} {c : Col} {cs : List Col} {hs : List Hit}

def blocked78 (s : Bool) (i : Nat) : Prop :=
  i = 3 ∨ i = 5 ∨ (s = false ∧ i = 4)

instance (s : Bool) (i : Nat) : Decidable (blocked78 s i) := by unfold blocked78; infer_instance

def unblocked78 (e : Hit) : Prop := e.g = 14 → ¬blocked78 e.second e.i

def BanCap78 : Prop :=
  ∀ (xs : List Hit), Projection 11 8 8 none 0 xs → (∀ e ∈ xs, unblocked78 e) → weight xs ≤ 40

structure Column78 (h : Nat) (c : Col) (P Q : Plane) : Prop where
  skip : ∀ {v}, v.length=11 → ∀ seen, value h Q false v ≤ value h P seen v
  take : ∀ {v w i}, Asc v i w → v.length=11 → unblocked78 (c.event i) → ∀ seen,
    value h P (seenAfter seen (c.event i)) w + gain seen (c.event i) ≤ value h P seen v

theorem Book.active78 (B : Book h g P Q) (eq : g=14-c.shift) : Column78 h c P Q :=
  ⟨(B.active eq).skip,fun s len _ => (B.active eq).take s len⟩

theorem Book.idle78 (B : Book h g P Q)
    (silent : 14 ≤ c.shift ∨ blocked78 c.second (14-c.shift)) : Column78 h c P P := by
  constructor
  · intro v _ seen
    simp only [value,Bool.toNat_false]
    omega
  · intro v w i step len ok seen
    apply pay seen
    have pos := step.range.1
    have m := B.move step len
    have no : (c.event i).g ≠ 14 := by
      intro center
      apply ok center
      simp only [Col.event] at center ⊢
      rw [show i=14-c.shift by omega]
      exact silent.resolve_left (by omega)
    rw [ite_eq_right no]
    omega

inductive Series78 (h : Nat) : List Col → Plane → Prop where
  | nil : Series78 h [] []
  | cons {c : Col} {cs : List Col} {P Q : Plane} (col : Column78 h c P Q)
      (tail : Series78 h cs Q) : Series78 h (c::cs) P

theorem Series78.upper (st : Series78 h cs P) (sche : Scheduled cs)
    (path : Walk cs v w hs) (len : v.length=11) (seen : Bool)
    (ok : ∀ e ∈ hs, unblocked78 e) : credit cs seen hs ≤ value h P seen v := by
  induction path generalizing P seen with
  | stop => simp [credit,weight,mid]
  | @skip cs c v w hs next ih =>
    cases st with
    | cons col rest =>
      have tail : Scheduled cs := (List.nodup_cons.mp sche).2
      rw [credit_skip sche seen next]
      exact (ih rest tail len false ok).trans (col.skip len seen)
  | @take cs c v u w hs i swap leg next ih =>
    have b := ih st sche (swap.perm.length_eq.symm.trans len) (seenAfter seen (c.event i))
      (fun e he => ok e (List.mem_cons_of_mem _ he))
    cases st with
    | cons col rest =>
      rw [credit_take,Nat.add_comm]
      exact (Nat.add_le_add_right b _).trans (col.take swap len (ok _ List.mem_cons_self) seen)

theorem Series78.bound (st : Series78 h (columns 11 8 8 none 0) P)
    (sche : Scheduled (columns 11 8 8 none 0))
    (limit : value h P false (List.range 11) ≤ 40) : BanCap78 := by
  intro xs path ok
  rw [← credit_cold (columns 11 8 8 none 0) xs]
  exact (st.upper sche path List.length_range false ok).trans limit

end H30.Cert.W11
