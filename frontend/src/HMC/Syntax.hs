{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveGeneric #-}

module HMC.Syntax where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import GHC.Generics (Generic)

type Agent = String
type JurisdictionId = String
type Priority = Integer

-- | The universal identifier for physical nature and brute reality.
world :: Agent
world = "World"

-- | An actor pattern that matches people and jurisdictions.
anyone :: Agent
anyone = "Anyone"

matchesAgent :: Agent -> Agent -> Bool
matchesAgent patternAgent actual
  | patternAgent == anyone && actual /= world = True
  | otherwise = patternAgent == actual

-- | The four normative states of a legal relation.
data TDNU
  = T  -- ^ Defined, triggered, and undefeated.
  | D  -- ^ Defined and triggered, but defeated.
  | N  -- ^ Defined, with a false condition precedent.
  | U  -- ^ Undefined in the normative order.
  deriving (Eq, Ord, Show, Read, Enum, Bounded, Generic)

-- | Conjunction for severable relations, with dominance U, N, D, T.
andTDNU :: TDNU -> TDNU -> TDNU
andTDNU U _ = U
andTDNU _ U = U
andTDNU N _ = N
andTDNU _ N = N
andTDNU D _ = D
andTDNU _ D = D
andTDNU T T = T

-- | Conduct terms compared up to ACI and De Morgan duality. An atom names
-- the deed, its actor, and its grounding jurisdiction. Anyone can be used
-- as an actor pattern in required conduct. Grounding in World is physical.
data Action
  = Atom String Agent JurisdictionId
  | Joint Action Action     -- ^ Concurrent conduct.
  | Elective Action Action  -- ^ An indivisible alternative (the Ross Shield).
  | Negate Action           -- ^ Jural dual.
  deriving (Eq, Ord, Show, Read, Generic)

-- | Privilege denies the duty to refrain. Immunity denies the
-- counterparty's power over the immunity holder.
data HohfeldianType
  = Duty
  | Privilege
  | Power
  | Immunity
  deriving (Eq, Ord, Show, Read, Enum, Bounded, Generic)

data JuralRelation = JuralRelation
  { relationType :: HohfeldianType
  , action       :: Action
  , holder       :: Agent
  , counterparty :: Agent
  , jurisdiction :: JurisdictionId
  } deriving (Eq, Ord, Show, Read, Generic)

-- | Factual and relational conditions evaluated as Booleans.
data Element
  = Always
  | Never
  | RequireAction Action
  | RequireRelation JuralRelation
  | And Element Element
  | Or Element Element
  | Not Element
  deriving (Eq, Ord, Show, Read, Generic)

-- | A rule asserts a relation or emits an institutional action.
data Conclusion
  = Rel JuralRelation
  | Act Action
  deriving (Eq, Ord, Show, Read, Generic)

data Rule = Rule
  { rulePriority :: Priority
  , condition    :: Element
  , conclusion   :: Conclusion
  } deriving (Eq, Ord, Show, Read, Generic)

type RuleId = (JurisdictionId, Priority)

data Jurisdiction = Jurisdiction
  { jurisdictionId       :: JurisdictionId
  , jurisdictionPriority :: Priority
  , rules                :: Set.Set Rule
  } deriving (Eq, Show, Generic)

data Context = Context
  { jurisdictionRegistry :: Map.Map JurisdictionId Jurisdiction
  , observations         :: Map.Map Action Bool
  } deriving (Eq, Show, Generic)

-- | The defined, canonical relation components at one clock tick.
type LegalState = Map.Map JuralRelation TDNU

-- | Static compilation errors, checked in category order.
data ValidationError
  -- A. Scope and referential integrity.
  = UnknownJurisdiction JurisdictionId
  -- ^ A jurisdiction reference has no matching registry entry.
  | NonConcreteRelationParty JuralRelation
  -- ^ Relation holders and counterparties must identify specific parties.
  | MissingObservations [Action]
  -- ^ Required atomic facts must be observed or produced by an Act rule.
  | RequiringUndefinedRelation RuleId JuralRelation
  -- ^ A relation prerequisite needs a potential definition in the forum.
  -- B. External observations and internal computation.
  | NonAtomicObservation Action
  -- ^ Observation keys must be atoms.
  | NonConcreteObservation Action
  -- ^ An observation cannot use Anyone in place of the actor.
  | ContentiousObservation RuleId Action
  -- ^ The same action has an observation and an internal producer.
  -- C. Determinism and termination.
  | DuplicateJurisdictionPriority Priority
  -- ^ Jurisdiction priorities are unique across the forum.
  | DuplicateRulePriority JurisdictionId Priority
  -- ^ Rule priorities are unique within each source jurisdiction.
  | CyclicDependencies [RuleId]
  -- ^ The extended prerequisite and defeat graph contains a cycle.
  -- D. Normative and action integrity.
  | InconsistentDuties RuleId
  -- ^ One rule concludes a duty to perform an action and its jural dual.
  | NonAtomicInstitutionalAction RuleId Action
  -- ^ An Act conclusion must be an atom.
  -- E. Authority.
  | UnauthorizedInstitutionalAction RuleId Action
  -- ^ A jurisdiction needs a concrete institutional actor and grounding
  -- within its authority.
  -- Query target.
  | NonAtomicQuery JuralRelation
  -- ^ Query a single canonical component of a severable relation.
  deriving (Eq, Show, Generic)
