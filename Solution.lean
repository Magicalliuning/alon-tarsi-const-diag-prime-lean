module

public import AlonTarsiConstDiagPrime

@[expose] public section

namespace EvenOddLatinSquares

theorem alon_tarsi.variants.const_diag_prime (p : ℕ) (hp : p.Prime) :
    Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} :=
  AlonTarsiConstDiagPrime.const_diag_prime_proof p hp

end EvenOddLatinSquares
