# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| AbsolutelyContinuous | definition | definition | closed | - | - | FiniteProbabilityLaw |
| BernoulliLaw | definition | definition | closed | - | - | FiniteProbabilityLaw |
| BinaryEntropy | definition | definition | closed | - | - | Preamble |
| BinaryEntropyBernoulli | lemma | proof | closed | - | - | BernoulliLaw, BinaryEntropy, FiniteEntropy |
| BinaryEntropyBinomialTail | theorem | proof | closed | - | - | BernoulliLaw, BinaryEntropy, BinaryEntropyBernoulli, BinaryEntropyMonotoneHalf, ConditionalEntropyRangeBound, EntropyDeterministicMap, EntropyRangeBound, EntropyRelativeUniform, EntropySubadditivity, FiniteMarginalAt, FinitePushforward, FiniteRelativeEntropy |
| BinaryEntropyMonotoneHalf | lemma | proof | closed | - | - | BinaryEntropy |
| BregmanAvailableCardLeRelativeRank | helper | proof | closed | - | Available values inject into the relative-rank tail | BregmanSupportedPermutations |
| BregmanFixedRowRankLogAverage | lemma | proof | closed | - | Fixed-row rank average in Br\'egman's argument | BregmanRankLogAverage, BregmanSupportedPermutations, UniformProbabilityLaw, UniformRelativeRank |
| BregmanMinc | theorem | proof | closed | - | Br\'egman--Minc | BregmanPositiveRowCase, BregmanZeroRowCase |
| BregmanPermanentSupportedPermutations | lemma | proof | closed | - | Permanent as supported permutations | BregmanSupportedPermutations |
| BregmanPositiveEntropyBound | lemma | proof | closed | - | Positive-row entropy bound | BregmanAvailableCardLeRelativeRank, BregmanFixedRowRankLogAverage, BregmanRankLogAverage, BregmanSupportedPermutations, RandomisedChainRuleCoordinateSupports, UniformRelativeRank |
| BregmanPositiveRowCase | lemma | proof | closed | - | Positive-row Br\'egman case | BregmanPermanentSupportedPermutations, BregmanPositiveEntropyBound |
| BregmanRankLogAverage | helper | proof | closed | - | Average logarithm of ranks | Preamble |
| BregmanRowSupport | definition | definition | closed | - | - | ZeroOneMatrix |
| BregmanSupportedPermutations | definition | definition | closed | - | - | BregmanRowSupport |
| BregmanZeroRowCase | lemma | proof | closed | - | Zero-row Br\'egman case | BregmanPermanentSupportedPermutations |
| ConditionalEntropyRangeBound | lemma | proof | closed | - | - | ConditionalFiberRestrictedEntropyRange, EntropyRangeBound, FiniteConditionalEntropy, FiniteConditionalMass, FiniteMarginalRight, FiniteProbabilityLaw |
| ConditionalEntropySubadditivity | theorem | proof | closed | - | - | EntropySubadditivity, FiniteConditionalEntropy, FiniteConditionalMass, FiniteConditionalMutualIndependence, FiniteMarginalRight, FiniteProbabilityLaw, FinitePushforward |
| ConditionalFiberRestrictedEntropyRange | lemma | proof | closed | - | - | EntropyRangeBound, FiniteConditionalEntropy, FiniteConditionalMass, FiniteEntropy, FiniteMarginalRight, FiniteProbabilityLaw |
| ConditioningReducesEntropy | theorem | proof | closed | - | - | ConditioningReducesEntropyLeft, ConditioningReducesEntropyRight, EntropyDefectRelativeEntropy, EntropyPairChainRule, FiniteConditionalEntropy, FiniteConditionalIndependence, FiniteConditionalMass, FiniteMarginalLeft, FiniteMarginalRight, FinitePairIndependence, FiniteProbabilityLaw, FinitePushforward, RelativeEntropyNonnegative |
| ConditioningReducesEntropyLeft | lemma | proof | closed | - | - | ConditioningReducesEntropyRight, EntropyDefectRelativeEntropy, EntropyPairChainRule, FiniteConditionalEntropy, FiniteConditionalIndependence, FiniteConditionalMass, FiniteJointAbsolutelyContinuousProduct, FiniteMarginalRight, FiniteProbabilityLaw, FinitePushforward, RelativeEntropyNonnegative |
| ConditioningReducesEntropyRight | lemma | proof | closed | - | - | EntropyDefectRelativeEntropy, EntropyPairChainRule, FiniteConditionalEntropy, FiniteEntropy, FiniteJointAbsolutelyContinuousProduct, FiniteMarginalLeft, FiniteMarginalRight, FinitePairIndependence, FiniteProbabilityLaw, FinitePushforward, RelativeEntropyNonnegative |
| DataProcessing | theorem | proof | closed | - | - | AbsolutelyContinuous, FiniteConditionalMass, FiniteProbabilityLaw, FinitePushforward, FiniteRelativeEntropy, PushforwardAbsolutelyContinuous, RelativeEntropyFiberDecomposition, RelativeEntropyNonnegative |
| EntropyChainRule | theorem | proof | closed | - | - | EntropyChainRuleFixedOrder, EntropyDeterministicMap, FiniteConditionalEntropy, FiniteEntropy, FiniteProbabilityLaw, FinitePushforward, FinitePushforwardComp |
| EntropyChainRuleFixedOrder | lemma | proof | closed | - | - | EntropyDeterministicMap, EntropyPairChainRule, FiniteConditionalEntropy, FiniteConditionalMass, FiniteEntropy, FiniteEntropySubsingleton, FiniteMarginalRight, FiniteProbabilityLaw, FinitePushforward, FinitePushforwardComp, FiniteTelescopingSum |
| EntropyDefectRelativeEntropy | lemma | proof | closed | - | - | FiniteEntropy, FiniteJointAbsolutelyContinuousProduct, FiniteMarginalAt, FinitePiProductLaw, FiniteProbabilityLaw, FinitePushforward, FiniteRelativeEntropy |
| EntropyDeterministicMap | lemma | proof | closed | - | - | EntropyPairChainRule, FiniteConditionalEntropy, FiniteConditionalMass, FiniteEntropy, FiniteMarginalRight, FiniteProbabilityLaw, FinitePushforward |
| EntropyPairChainRule | lemma | proof | closed | - | - | FiniteConditionalEntropy, FiniteConditionalMass, FiniteEntropy, FiniteMarginalRight, FiniteProbabilityLaw |
| EntropyRangeBound | lemma | proof | closed | - | - | AbsolutelyContinuous, EntropyRelativeUniform, FiniteEntropy, FiniteProbabilityLaw, RelativeEntropyNonnegative, UniformProbabilityLaw |
| EntropyRelativeUniform | lemma | proof | closed | - | - | AbsolutelyContinuous, FiniteCrossEntropy, FiniteProbabilityLaw, RelativeCrossEntropy, UniformProbabilityLaw |
| EntropySubadditivity | theorem | proof | closed | - | - | EntropyDefectRelativeEntropy, FiniteMutualIndependence, RelativeEntropyNonnegative |
| FiniteConditionalEntropy | definition | definition | closed | - | - | FiniteConditionalMass |
| FiniteConditionalIndependence | definition | definition | closed | - | - | FiniteConditionalMass, FinitePushforward |
| FiniteConditionalMass | definition | definition | closed | - | - | FiniteMarginalRight |
| FiniteConditionalMutualIndependence | definition | definition | closed | - | - | FiniteConditionalMass |
| FiniteCrossEntropy | definition | definition | closed | - | - | AbsolutelyContinuous |
| FiniteEntropy | definition | definition | closed | - | - | FiniteProbabilityLaw |
| FiniteEntropySubsingleton | lemma | proof | closed | - | - | FiniteEntropy, FiniteProbabilityLaw |
| FiniteHypergraph | definition | definition | closed | - | - | Preamble |
| FiniteJointAbsolutelyContinuousProduct | lemma | proof | closed | - | - | AbsolutelyContinuous, FiniteMarginalAt, FinitePiProductLaw, FiniteProbabilityLaw, FinitePushforward |
| FiniteLogJensen | helper | proof | closed | - | Finite logarithmic Jensen inequality | Preamble |
| FiniteMarginalAt | definition | definition | closed | - | - | FinitePushforward |
| FiniteMarginalLeft | definition | definition | closed | - | - | FinitePushforward |
| FiniteMarginalRight | definition | definition | closed | - | - | FinitePushforward |
| FiniteMutualIndependence | definition | definition | closed | - | - | FiniteMarginalAt, FinitePiProductLaw |
| FinitePairIndependence | definition | definition | closed | - | - | FiniteMarginalLeft, FiniteMarginalRight |
| FinitePiProductLaw | definition | definition | closed | - | - | FiniteProbabilityLaw |
| FiniteProbabilityLaw | definition | definition | closed | - | - | Preamble |
| FiniteProductCubeSupport | definition | definition | closed | - | - | FiniteProbabilityLaw |
| FinitePushforward | definition | definition | closed | - | - | FiniteProbabilityLaw |
| FinitePushforwardComp | lemma | proof | closed | - | - | FinitePushforward |
| FiniteRelativeEntropy | definition | definition | closed | - | - | AbsolutelyContinuous |
| FiniteTelescopingSum | helper | proof | closed | - | - | Preamble |
| HypergraphCodegree | definition | definition | closed | - | - | FiniteHypergraph |
| HypergraphDRegular | definition | definition | closed | - | - | FiniteHypergraph |
| HypergraphKUniform | definition | definition | closed | - | - | FiniteHypergraph |
| HypergraphMaxCodegree | definition | definition | closed | - | - | HypergraphCodegree |
| HypergraphPerfectMatching | definition | definition | closed | - | - | FiniteHypergraph |
| HypergraphPerfectMatchingCount | definition | definition | closed | - | - | HypergraphPerfectMatching |
| LuriaAvailableCountExpectationSum | lemma | proof | closed | - | Expected available count as a sum of edge probabilities | HypergraphDRegular, HypergraphKUniform, HypergraphPerfectMatching, LuriaAvailableEdges, LuriaPriorityExperiment |
| LuriaAvailableEdgeBound | lemma | proof | closed | - | Available-edge bound | HypergraphDRegular, HypergraphKUniform, HypergraphPerfectMatching, LuriaAvailableCountExpectationSum, LuriaAvailableEdges, LuriaBadEdgesThrough, LuriaIndependentUniformPriorities, LuriaNonbadEdgeAvailabilityLowerTail, LuriaPriorityExperiment |
| LuriaAvailableEdges | definition | definition | closed | - | - | LuriaBadEdgesThrough |
| LuriaAvailableEdgesConstruction | helper | proof | closed | - | Construction of Luria available-edge data | LuriaAvailableEdges |
| LuriaAvailableFiniteComparisonSupport | lemma | proof | closed | - | Available-edge finite-comparison support | LuriaAvailableEdges, LuriaBadEdgesThrough, LuriaFiniteProductPriorityCalculus |
| LuriaAvailableLogFinitePartition | helper | proof | closed | - | Available-count logs have a finite availability-cell partition | LuriaAvailableEdges, LuriaPriorityExperiment |
| LuriaAvailableLogFirstSplit | lemma | proof | closed | - | Transported first/nonfirst split for the log available count | LuriaAvailableEdges, LuriaAvailableFiniteComparisonSupport, LuriaFiniteProductPriorityCalculus |
| LuriaBadEdgeCount | lemma | proof | closed | - | Bad-edge count | HypergraphCodegree, HypergraphKUniform, HypergraphMaxCodegree, HypergraphPerfectMatching, LuriaBadEdges, LuriaBadEdgesThrough |
| LuriaBadEdges | definition | definition | closed | - | - | HypergraphPerfectMatching |
| LuriaBadEdgesThrough | definition | definition | closed | - | - | LuriaBadEdges |
| LuriaCoordinateSupportAvailableBridge | helper | proof | closed | - | Coordinate supports are bounded by available counts | HypergraphDRegular, HypergraphKUniform, HypergraphPerfectMatchingCount, LuriaAvailableEdges, LuriaAvailableLogFinitePartition, LuriaCoordinateSupportTieFreeAvailableComparison, LuriaFixedMatchingCoordinateSupportExpectationComparison, LuriaOrderingSupportFinitePartition, LuriaPerfectMatchingCoordinateEncoding, LuriaPriorityExperiment, LuriaPriorityExperimentFiniteLinearCombinationMono, LuriaPriorityExperimentFiniteTieUnionNull, RandomisedChainRuleCoordinateSupports, UniformProbabilityLaw |
| LuriaCoordinateSupportTieFreeAvailableComparison | helper | proof | closed | - | Tie-free coordinate support is available | HypergraphPerfectMatching, LuriaAvailableEdges, LuriaPriorityExperiment |
| LuriaDirectProductFirstnessProbabilityLaws | helper | proof | closed | - | Direct product-cube firstness probability laws | LuriaFiniteProductPriorityDirectProductCubeDisintegrationStageConstruction |
| LuriaEntropyIntegralBound | lemma | proof | closed | - | Entropy integral bound | EntropyDeterministicMap, EntropyRangeBound, HypergraphDRegular, HypergraphKUniform, HypergraphMaxCodegree, HypergraphPerfectMatching, HypergraphPerfectMatchingCount, LuriaAvailableEdgeBound, LuriaAvailableEdges, LuriaAvailableEdgesConstruction, LuriaBadEdgeCount, LuriaCoordinateSupportAvailableBridge, LuriaExpectedLogAvailableCountBound, LuriaExpectedLogAvailableCountIntegralBound, LuriaFirstConditionedExpectationNormalForm, LuriaIndependentUniformPriorities, LuriaPriorityExperiment, LuriaPriorityExperimentConstruction, LuriaProductCubePriorityOrderingLaw, LuriaVertexBadIntegralAggregation, RandomisedChainRuleCoordinateSupports |
| LuriaExpectedLogAvailableCountBound | lemma | proof | closed | - | Expected logarithmic available-count bound | FiniteLogJensen, HypergraphDRegular, HypergraphKUniform, HypergraphPerfectMatching, LuriaAvailableEdgeBound, LuriaAvailableEdges, LuriaAvailableFiniteComparisonSupport, LuriaBadEdgesThrough, LuriaPriorityExperiment |
| LuriaExpectedLogAvailableCountIntegralBound | helper | proof | closed | - | - | LuriaBadEdgesThrough, LuriaExpectedLogAvailableCountBound |
| LuriaFiniteProductPriorityCalculus | definition | definition | closed | - | - | FiniteProbabilityLaw |
| LuriaFiniteProductPriorityCalculusConstruction | lemma | proof | closed | - | Finite product priority calculus | LuriaFiniteProductPriorityCalculus, LuriaFiniteProductPriorityDisintegrationStageConstruction |
| LuriaFiniteProductPriorityConcreteStage | definition | definition | closed | - | - | FiniteProductCubeSupport |
| LuriaFiniteProductPriorityDirectProductCubeDisintegrationStageConstruction | helper | proof | closed | - | Direct product-cube disintegration stage | FiniteProductCubeSupport, LuriaFiniteProductPriorityConcreteStage, LuriaFiniteProductPriorityDisintegrationStage, LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage, LuriaFiniteProductPriorityProductCubeOrderingLawPackage, LuriaProductCubePriorityOrdering, LuriaProductCubePriorityOrderingLaw, LuriaProductCubePriorityOrderingPushforward, LuriaProductCubePriorityOrderingStrictPriority, LuriaProductCubePriorityTieExpectationZero |
| LuriaFiniteProductPriorityDisintegrationStage | definition | definition | closed | - | - | LuriaFiniteProductPriorityOrderingStage |
| LuriaFiniteProductPriorityDisintegrationStageConstruction | helper | proof | closed | - | Disintegration stage | LuriaFiniteProductPriorityDirectProductCubeDisintegrationStageConstruction, LuriaFiniteProductPriorityDisintegrationStage |
| LuriaFiniteProductPriorityLowerTailFirstnessStage | definition | definition | closed | - | - | LuriaFiniteProductPriorityConcreteStage |
| LuriaFiniteProductPriorityOrderingStage | definition | definition | closed | - | - | LuriaFiniteProductPriorityLowerTailFirstnessStage |
| LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage | helper | proof | closed | - | Product-cube lower-tail and firstness package | LuriaFiniteProductPriorityLowerTailFirstnessStage, LuriaFiniteProductPriorityProductCubeSupportExtras, LuriaFiniteProductPriorityProductCubeSupportPackage, LuriaProductCubeAnalyticFieldFacts, LuriaProductCubeBoundedFiniteComparison, LuriaProductCubeConditionalExpectation, LuriaProductCubeConditionalProbability, LuriaProductCubeConditionalProbabilityLeOne, LuriaProductCubeConditionalProbabilityMonotone, LuriaProductCubeConditionalProbabilityNonnegative, LuriaProductCubeCoordinateDisintegration, LuriaProductCubeFiberCongruence, LuriaProductCubeFiniteComparisonEvent, LuriaProductCubeFiniteLinearity, LuriaProductCubeFirstnessLowerTailIndependence, LuriaProductCubeFirstnessNormalization, LuriaProductCubeLowerTailSectionProbability, LuriaProductCubeMeasure, LuriaProductCubeMeasureNormalization, LuriaProductCubePriorityOrdering, LuriaProductCubePriorityOrderingCellSupport, LuriaProductCubePriorityOrderingLaw, LuriaProductCubeSectionNormalization, LuriaProductCubeUnconditionalExpectation |
| LuriaFiniteProductPriorityProductCubeOrderingLawPackage | helper | proof | closed | - | Product-cube ordering law package | LuriaFiniteProductPriorityOrderingStage, LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage, LuriaProductCubePriorityOrdering, LuriaProductCubePriorityOrderingLaw, LuriaProductCubePriorityOrderingPushforward, LuriaProductCubePriorityOrderingStrictPriority, LuriaProductCubePriorityTieExpectationZero, LuriaProductCubeUnconditionalExpectation |
| LuriaFiniteProductPriorityProductCubeSupportExtras | definition | definition | closed | - | - | FiniteProductCubeSupport |
| LuriaFiniteProductPriorityProductCubeSupportPackage | helper | proof | closed | - | Product-cube support package | LuriaFiniteProductPriorityProductCubeSupportExtras, LuriaProductCubeAnalyticFieldFacts, LuriaProductCubeBoundedFiniteComparison, LuriaProductCubeConditionalExpectation, LuriaProductCubeConditionalProbability, LuriaProductCubeConditionalProbabilityNonnegative, LuriaProductCubeCoordinateDisintegration, LuriaProductCubeFiberCongruence, LuriaProductCubeFiniteComparisonEvent, LuriaProductCubeFiniteLinearity, LuriaProductCubeLowerTailSectionProbability, LuriaProductCubeMeasure, LuriaProductCubeMeasureNormalization, LuriaProductCubePriorityOrdering, LuriaProductCubePriorityOrderingCellSupport, LuriaProductCubePriorityOrderingLaw, LuriaProductCubeSectionNormalization, LuriaProductCubeUnconditionalExpectation |
| LuriaFirstConditionedExpectationNormalForm | helper | proof | closed | - | First-conditioned expectation of a finite normal form | LuriaFiniteProductPriorityConcreteStage |
| LuriaFixedMatchingCoordinateSupportExpectationComparison | helper | proof | closed | - | Fixed-matching coordinate supports are bounded in expectation | LuriaAvailableLogFinitePartition, LuriaCoordinateSupportTieFreeAvailableComparison, LuriaOrderingSupportFinitePartition, LuriaPriorityExperimentFiniteLinearCombinationMono, LuriaPriorityExperimentFiniteTieUnionNull |
| LuriaIndependentUniformPriorities | definition | definition | closed | - | - | Preamble |
| LuriaIntegralLimit | lemma | proof | closed | - | Luria integral limit | Preamble |
| LuriaNonbadEdgeAvailabilityLowerTail | helper | proof | closed | - | Nonbad available edges imply the lower-tail event | HypergraphDRegular, HypergraphKUniform, HypergraphPerfectMatching, LuriaAvailableEdges, LuriaBadEdges, LuriaBadEdgesThrough, LuriaIndependentUniformPriorities, LuriaPriorityExperiment |
| LuriaOrderingSupportFinitePartition | helper | proof | closed | - | Ordering support logs have a finite ordering-cell partition | LuriaAvailableEdges, LuriaPriorityExperiment |
| LuriaPerfectMatchingCoordinateEncoding | helper | proof | closed | - | Perfect matchings are encoded by their matching-edge coordinates | HypergraphKUniform, HypergraphPerfectMatchingCount, LuriaAvailableEdges |
| LuriaPerfectMatchings | theorem | proof | closed | - | Luria | HypergraphDRegular, HypergraphKUniform, HypergraphMaxCodegree, HypergraphPerfectMatchingCount, LuriaEntropyIntegralBound, LuriaIntegralLimit |
| LuriaPriorityExperiment | definition | definition | closed | - | - | FiniteProbabilityLaw, HypergraphDRegular, HypergraphKUniform, LuriaAvailableEdges, LuriaBadEdgesThrough, LuriaIndependentUniformPriorities |
| LuriaPriorityExperimentConstruction | lemma | proof | closed | - | Construction of the priority experiment | HypergraphDRegular, HypergraphKUniform, HypergraphPerfectMatching, LuriaAvailableEdges, LuriaAvailableFiniteComparisonSupport, LuriaAvailableLogFirstSplit, LuriaDirectProductFirstnessProbabilityLaws, LuriaFiniteProductPriorityCalculus, LuriaFiniteProductPriorityCalculusConstruction, LuriaFiniteProductPriorityDirectProductCubeDisintegrationStageConstruction, LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage, LuriaIndependentUniformPriorities, LuriaPriorityExperiment, LuriaProductCubeConditionalProbabilityNonnegative, LuriaProductCubePriorityOrdering, LuriaProductCubePriorityOrderingLaw, LuriaProductCubePriorityOrderingPushforward, LuriaProductCubePriorityOrderingStrictPriority, LuriaProductCubePriorityTieExpectationZero |
| LuriaPriorityExperimentFiniteLinearCombinationMono | helper | proof | closed | - | Coefficientwise monotonicity for finite indicator combinations | LuriaPriorityExperiment |
| LuriaPriorityExperimentFiniteTieUnionNull | helper | proof | closed | - | Finite unions of priority ties are null | LuriaPriorityExperiment |
| LuriaProductCube | definition | definition | closed | - | - | Preamble |
| LuriaProductCubeAnalyticFieldFacts | helper | proof | closed | - | Finite-comparison measurability and integrability | LuriaProductCubeBoundedFiniteComparison, LuriaProductCubeMeasure, LuriaProductCubeMeasureNormalization |
| LuriaProductCubeBoundedFiniteComparison | definition | definition | closed | - | - | LuriaProductCubeFiniteComparisonEvent |
| LuriaProductCubeConditionalExpectation | definition | definition | closed | - | - | LuriaProductCubeUnconditionalExpectation |
| LuriaProductCubeConditionalProbability | definition | definition | closed | - | - | LuriaProductCubeConditionalExpectation |
| LuriaProductCubeConditionalProbabilityInterZero | helper | proof | closed | - | Zero product-cube section mass passes to intersections | LuriaProductCubeAnalyticFieldFacts, LuriaProductCubeConditionalProbability, LuriaProductCubeFiniteComparisonEvent, LuriaProductCubeMeasureNormalization, LuriaProductCubeSectionFiniteComparisonEvent |
| LuriaProductCubeConditionalProbabilityLeOne | helper | proof | closed | - | Concrete conditional probabilities are at most one | LuriaProductCubeConditionalExpectation, LuriaProductCubeConditionalProbability, LuriaProductCubeConditionalProbabilityMonotone, LuriaProductCubeSectionNormalization |
| LuriaProductCubeConditionalProbabilityMonotone | helper | proof | closed | - | Fiber monotonicity of concrete conditional probabilities | LuriaProductCubeAnalyticFieldFacts, LuriaProductCubeBoundedFiniteComparison, LuriaProductCubeConditionalExpectation, LuriaProductCubeConditionalProbability, LuriaProductCubeSectionFiniteComparisonEvent |
| LuriaProductCubeConditionalProbabilityNonnegative | helper | proof | closed | - | Nonnegativity of concrete conditional probabilities | LuriaProductCubeConditionalExpectation, LuriaProductCubeConditionalProbability |
| LuriaProductCubeCoordinateDisintegration | helper | proof | closed | - | One-coordinate product-cube disintegration | LuriaProductCubeAnalyticFieldFacts, LuriaProductCubeBoundedFiniteComparison, LuriaProductCubeConditionalProbability, LuriaProductCubeCoordinateUpdateMeasurePreserving, LuriaProductCubeIndicatorCoordinateDisintegration |
| LuriaProductCubeCoordinateUpdateMeasurePreserving | helper | proof | closed | - | Coordinate-update transport for the product cube | LuriaProductCubeMeasure |
| LuriaProductCubeFiberCongruence | helper | proof | closed | - | Coordinate-fiber congruence | LuriaProductCubeConditionalProbability |
| LuriaProductCubeFiniteComparisonEvent | definition | definition | closed | - | - | LuriaProductCube |
| LuriaProductCubeFiniteLinearity | helper | proof | closed | - | Finite linearity of product-cube expectations | LuriaProductCubeAnalyticFieldFacts, LuriaProductCubeConditionalProbability, LuriaProductCubeSectionFiniteComparisonEvent |
| LuriaProductCubeFirstnessLowerTailIndependence | helper | proof | closed | - | Product-cube firstness lower-tail independence | LuriaProductCubeConditionalProbability, LuriaProductCubeLowerTailSectionProbability |
| LuriaProductCubeFirstnessNormalization | helper | proof | closed | - | Product-cube firstness normalization | LuriaProductCubeBoundedFiniteComparison, LuriaProductCubeConditionalProbabilityInterZero, LuriaProductCubeFiniteLinearity |
| LuriaProductCubeIndicatorCoordinateDisintegration | helper | proof | closed | - | Indicator coordinate disintegration for finite-comparison events | LuriaProductCubeAnalyticFieldFacts, LuriaProductCubeConditionalProbability, LuriaProductCubeCoordinateUpdateMeasurePreserving, LuriaProductCubeSectionFiniteComparisonEvent |
| LuriaProductCubeLowerTailSectionProbability | helper | proof | closed | - | Lower-tail section probabilities | LuriaProductCubeConditionalProbability |
| LuriaProductCubeMeasure | definition | definition | closed | - | - | LuriaProductCube |
| LuriaProductCubeMeasureNormalization | helper | proof | closed | - | Product-cube mass normalization | LuriaProductCubeUnconditionalExpectation |
| LuriaProductCubePriorityOrdering | definition | definition | closed | - | - | LuriaProductCube |
| LuriaProductCubePriorityOrderingCellSupport | helper | proof | closed | - | Finite-comparison support for ordering cells | LuriaProductCubeFiniteComparisonEvent, LuriaProductCubePriorityOrdering |
| LuriaProductCubePriorityOrderingLaw | definition | definition | closed | - | - | LuriaProductCubePriorityOrdering, LuriaProductCubePriorityOrderingLawExists |
| LuriaProductCubePriorityOrderingLawExists | helper | proof | closed | - | Ordering cell-mass law | FiniteProbabilityLaw, LuriaProductCubeAnalyticFieldFacts, LuriaProductCubeFiniteLinearity, LuriaProductCubeMeasureNormalization, LuriaProductCubePriorityOrdering, LuriaProductCubePriorityOrderingCellSupport, LuriaProductCubeUnconditionalExpectation |
| LuriaProductCubePriorityOrderingPushforward | helper | proof | closed | - | Ordering law is the pushforward law | LuriaProductCubeFiniteLinearity, LuriaProductCubePriorityOrderingLaw |
| LuriaProductCubePriorityOrderingStrictPriority | helper | proof | closed | - | Strict priorities determine the sorted order | LuriaProductCubePriorityOrdering |
| LuriaProductCubePriorityTieExpectationZero | helper | proof | closed | - | Product-cube priority ties have zero expectation | LuriaProductCubeBoundedFiniteComparison, LuriaProductCubeCoordinateDisintegration |
| LuriaProductCubeSectionFiniteComparisonEvent | helper | proof | closed | - | Finite-comparison events are stable under coordinate sections | LuriaProductCubeFiniteComparisonEvent |
| LuriaProductCubeSectionNormalization | helper | proof | closed | - | Coordinate-section normalization | LuriaProductCubeConditionalProbability, LuriaProductCubeFiniteComparisonEvent, LuriaProductCubeMeasureNormalization |
| LuriaProductCubeUnconditionalExpectation | definition | definition | closed | - | - | LuriaProductCubeMeasure |
| LuriaVertexBadIntegralAggregation | helper | proof | closed | - | Vertex aggregation for Luria's bad-edge integral | FiniteLogJensen |
| Preamble | preamble | preamble | closed | - | - | - |
| PushforwardAbsolutelyContinuous | lemma | proof | closed | - | - | AbsolutelyContinuous, FiniteProbabilityLaw, FinitePushforward |
| RandomisedChainRuleCoordinateSupports | lemma | proof | closed | - | Randomised chain rule for coordinate supports | ConditionalEntropyRangeBound, EntropyChainRule, EntropyChainRuleFixedOrder, EntropyDeterministicMap, EntropyRangeBound, FiniteConditionalEntropy, FiniteConditionalMass, FiniteEntropy, FinitePiProductLaw, FiniteProbabilityLaw, FinitePushforward, UniformProbabilityLaw |
| RealLogOneSubInvLe | lemma | proof | closed | - | - | Preamble |
| RelativeCrossEntropy | lemma | proof | closed | - | - | FiniteCrossEntropy, FiniteEntropy, FiniteProbabilityLaw, FiniteRelativeEntropy |
| RelativeEntropyFiberDecomposition | helper | proof | closed | - | - | AbsolutelyContinuous, FiniteProbabilityLaw, FinitePushforward, FiniteRelativeEntropy, PushforwardAbsolutelyContinuous |
| RelativeEntropyNonnegative | theorem | proof | closed | - | - | AbsolutelyContinuous, FiniteProbabilityLaw, FiniteRelativeEntropy, RealLogOneSubInvLe |
| UniformProbabilityLaw | definition | definition | closed | - | - | FiniteProbabilityLaw |
| UniformRelativeRank | lemma | proof | closed | - | Uniform relative rank | FiniteProbabilityLaw |
| ZeroOneMatrix | definition | definition | closed | - | - | Preamble |

**Total:** 139 nodes | **Closed:** 139 | **Open:** 0
