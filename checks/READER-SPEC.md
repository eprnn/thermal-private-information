# Mathematical specification for the thermal qubit checks

This frozen reader specification describes the completed checks associated with original registration SHA-256 4d3e190b97f8eaf5b8295bf40b66e86a66df72f97999f7831b7fbe1678989525. It has its own digest and omits the original registration’s procedural instructions.

## Channel and information quantities

Use the bare qubit generalized amplitude-damping channel with total relaxation p = 49/100 and bath excitation ν = 1/100. In the ground/excited basis its Kraus operators, in order, are

1. sqrt(1−ν) diag(1, sqrt(1−p))
2. sqrt((1−ν)p) |0⟩⟨1|
3. sqrt(ν) diag(sqrt(1−p), 1)
4. sqrt(νp) |1⟩⟨0|.

Bob receives the qubit with state B(ρ) = Σᵢ KᵢρKᵢ†. Eve receives the full four-dimensional Stinespring environment, with entries E(ρ)ᵢⱼ = Tr(KᵢρKⱼ†). Coherent information is I_c(ρ) = S(B(ρ)) − S(E(ρ)), in bits when S uses logarithms base two. A finite ensemble with mean ρ̄ has one-use private information I_c(ρ̄) − Σᵢ wᵢ I_c(ρᵢ), equivalently the difference of the receiver and environment Holevo informations. Mixed letters are allowed.

## Fixed private-information witness

Use equiprobable diagonal states diag(1−x,x) with x = 9/100 and 91/100, whose mean has x = 1/2. Enclose the output spectra, entropies, and the private-information gap for this fixed ensemble. The controls are the same pair at p = 1/2 and unchanged ν, the duplicated mean at p = 49/100, and the equiprobable pure basis states at p = 49/100. The two independent verifiers use a diagonal block calculation with Arb and a purification calculation with rational intervals.

## Full Bloch ball

At p = 49/100 and ν = 1/100, the forward one-use coherent-information maximum ranges over all qubit density matrices. Phase covariance reduces the coherence to a real nonnegative magnitude with square at most x(1−x). The full-ball Arb/Acb verifier bounds the entropy reduction in nats on the continuous receiver-determinant domain [4851/1000000, 1/4], with input determinant in [0, 1/4]. It uses 256-bit precision, one thread, at most 16,384 boxes and depth 20. A positive global lower bound is accepted only with no unresolved interval. Pure inputs have zero coherent information by Stinespring purity. The independent standard-library verifier checks a separate scalar entropy comparison in nats on 246 rational intervals of the same receiver-determinant domain. The full-ball statements concern one channel use.
