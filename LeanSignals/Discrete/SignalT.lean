namespace LeanSignals.Discrete

abbrev Time := Nat

@[simp]
def SignalT := ReaderT Time

@[simp]
def SignalT.id {m : Type → Type} [Pure m] : SignalT m Time := pure

@[simp]
def SignalT.translate {m: Type → Type} {α : Type} (s1 : SignalT m α) (s2: SignalT m Time) [Monad m] : SignalT m α :=
  fun t ↦ do
    let t2 : Time ← s2 t
    s1 (t + t2)

@[simp]
def SignalT.transform {m : Type → Type} {α : Type} (s1 : SignalT m α) (s2: SignalT m Time) [Monad m] : SignalT m α :=
  fun t ↦ (s2 t) >>= s1

instance {m : Type → Type} [Functor m] : (Functor (SignalT m)) where
  map := ((· ∘ ·) ∘ Functor.map)

instance {m : Type → Type} [Functor m] [LawfulFunctor m] : (LawfulFunctor (SignalT m)) where
  map_const := by intros; rfl
  id_map {α : Type} (signal : SignalT m α) : id <$> signal = signal := by
    funext t
    exact LawfulFunctor.id_map (signal t)
  comp_map {α β γ : Type} := by
    intro (f : α → β) (g : β → γ) (s : SignalT m α)
    funext t
    exact LawfulFunctor.comp_map f g (s t)

instance {m : Type → Type} [Applicative m] : (Applicative (SignalT m)) where
  pure {α : Type} (a : α) : SignalT m α := fun _ ↦ pure a
  seq {α β : Type} (f : SignalT m (α → β)) (s : Unit → SignalT m α) : SignalT m β :=
    fun t ↦ (f t) <*> (s () t)

instance {m : Type → Type} [Applicative m] [LawfulApplicative m] : (LawfulApplicative (SignalT m)) where
  seqLeft_eq := by intros; rfl
  seqRight_eq := by intros; rfl
  pure_seq {α β : Type} := by
    intro f signal
    funext t
    exact LawfulApplicative.pure_seq f (signal t)
  map_pure {α β : Type} := by
    intro f a
    funext _
    exact LawfulApplicative.map_pure f a
  seq_pure {α β : Type} := by
    intro signal a
    funext t
    exact LawfulApplicative.seq_pure (signal t) a
  seq_assoc {α β γ : Type} := by
    intro s1 s2 s3
    funext t
    exact LawfulApplicative.seq_assoc (s1 t) (s2 t) (s3 t)

instance {m : Type → Type} [Monad m]: (Monad (SignalT m)) where
  bind {α β : Type} (s : SignalT m α) (f : α → SignalT m β) : SignalT m β := fun t ↦
    do
      let a : α ← s t
      f a t

instance {m : Type → Type} [Monad m] [LawfulMonad m] : (LawfulMonad (SignalT m)) where
  bind_pure_comp {α β : Type} := by
    intro f signal
    funext t
    exact LawfulMonad.bind_pure_comp f (signal t)
  bind_map {α β : Type} := by
    intro f signal
    funext t
    exact LawfulMonad.bind_map (f t) (signal t)
  pure_bind {α β : Type} := by
    intro a f
    funext t
    exact LawfulMonad.pure_bind a (fun m : α ↦ f m t)
  bind_assoc {a β γ : Type} := by
    intro s1 f g
    funext t
    exact LawfulMonad.bind_assoc (s1 t) (fun a ↦ f a t) (fun b ↦ g b t)

@[simp]
theorem IdentityTimeTranslation [Monad m] [LawfulMonad m] : ∀ s : SignalT m α, SignalT.translate s (pure 0) = s := by
  intro s
  funext t
  simp [pure]

@[simp]
theorem IdentityTransform [Monad m] [LawfulMonad m] : ∀ s : SignalT m α, SignalT.transform s SignalT.id = s := by
  intro s
  funext t
  apply LawfulMonad.pure_bind

def Signal (α : Type) := SignalT Id α

instance : (Monad Signal) where
  pure {α : Type} (a : α) : Signal α := fun _ ↦ Pure.pure a
  bind {α β : Type} (s : Signal α) (f : α → Signal β) : Signal β := fun t ↦ do
    let s1 ← s t
    (f s1) t

instance : (LawfulMonad Signal) where
  map_const := by intros; rfl
  id_map := by intros; rfl
  seqLeft_eq := by intros; rfl
  seqRight_eq := by intros; rfl
  pure_seq := by intros; rfl
  bind_pure_comp := by intros; rfl
  bind_map := by intros; rfl
  pure_bind := by intros; rfl
  bind_assoc := by intros; rfl


end LeanSignals.Discrete
