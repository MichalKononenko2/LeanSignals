namespace LeanSignals.Discrete

abbrev Time := Nat

@[simp]
def SignalT := ReaderT Time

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
def SignalT.id (m : Type → Type) [Pure m] : SignalT m Time := pure

@[simp]
def SignalT.translate {m : Type → Type} {α : Type} (s : SignalT m α) : SignalT (SignalT m) α :=
  Function.curry (s ∘ Function.uncurry (· + ·))

@[simp]
def SignalT.zero {m : Type → Type} [Pure m] : SignalT m Time := fun _ ↦ pure 0

@[simp]
def SignalT.timeTransform {α : Type} {m : Type → Type} [Bind m] : SignalT m Time → SignalT m α → SignalT m α := Bind.kleisliRight



end LeanSignals.Discrete
