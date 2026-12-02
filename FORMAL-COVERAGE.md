# Formal scope of the thermal qubit communication result

The channel is fixed at relaxation probability 49/100 and equilibrium excited population 1/100. The receiver gets one qubit. The complementary output has dimension four and includes the bath purifier.

## What Lean proves

* `PrivacyChannel` constructs the four complex Kraus matrices, proves trace preservation and computes the receiver and environment determinant polynomials for arbitrary complex input coherence.
* `PrivacySpectra` connects the determinant polynomials to Hermitian spectra. The pure-input outputs have the same nonzero eigenvalues with multiplicity and therefore the same entropy.
* `PrivacyWitness.physicalPrivateGap_gt_00212` proves that the difference of the receiver and environment Holevo informations exceeds 0.00212 **bits per use** for equiprobable diagonal signals of excited populations 0.09 and 0.91. It starts with the physical channel, verifies the spectra of both signals and their average, and bounds the entropy terms. The theorem has no numerical hypotheses.
* `PrivacyEntropyIntegral` proves the entropy-difference integral for equal-trace finite spectra of the same length, including zero eigenvalues. The physical application pads the receiver spectrum with two zeros.
* `PrivacyReduction` proves the log-determinant inequality and partitions the allowed receiver determinants. Its `FourIntegralFloors` structure contains precisely the four scalar inequalities represented in Table 2.
* `PrivacyPhysical.mixed_coherentInformation_lt` and `PrivacyPhysical.maximum_coherentInformation_eq_zero` use those four inequalities. For every mixed qubit density matrix, the forward coherent information is strictly below minus the input determinant divided by 1000 **in nats**. In bits the divisor is 1000 times ln(2). The zero upper bound holds over all trace-one positive semidefinite complex qubit matrices and is attained by a pure input. The combined declaration is `PrivacyPhysical.fixed_point_witness`.

## External arithmetic and operational scope

The four premises require each of the four endpoint-integral comparisons to exceed 1/4000 in nats. The companion's ball-arithmetic replay checks all four rigorous lower enclosures. A separate rational comparison verifies the all-input sign by another entropy inequality. The numerical witness replays also establish the sharper printed bound of 0.0021217371697 bits per use. The Lean proof and both kinds of numerical evidence can be run separately.

The manuscript uses the published private coding theorem to turn the single-use mixed-ensemble witness into an asymptotic achievable private communication rate. The operational coding theorem is cited. The exact optimized private information and the regularized quantum capacity at this channel point remain open here. The result concerns private communication.
