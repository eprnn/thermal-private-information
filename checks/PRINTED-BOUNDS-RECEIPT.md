# Printed numerical claims replay

With Python 3.12.7 and Python-FLINT 0.9.0, a clean standalone reader package reproduced all four registered outputs and checked the frozen numerical excerpts. Original-spec mode also reproduced all four outputs and checked the revised manuscript TeX. Both modes compared the published scalar values against fresh certified enclosures with exact rational arithmetic.

Coverage includes every numeric row in Tables 1 and 2, the strict main gap above 0.0021217371697 bits per use, both endpoints of the witness and half-damping intervals, the Bob and Eve Holevo approximations, both other controls, and the conversion from the 1/4000 integral floor to the entropy bound. The nine entropy cells and the Bob and Eve values use nearest rounding. The four Table 2 decimals are downward floors.

An altered manuscript fixture raised the first Table 2 floor by one final decimal unit, from 0.0033747509346 to 0.0033747509347. The replay exited 1 and rejected that floor after the four original arithmetic comparisons passed. Original verifiers, registered outputs and numerical certificate tolerances were preserved.
