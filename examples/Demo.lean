namespace Demo

theorem first (n : Nat) : n = n := rfl

theorem second (n : Nat) : n = n := first n

end Demo
