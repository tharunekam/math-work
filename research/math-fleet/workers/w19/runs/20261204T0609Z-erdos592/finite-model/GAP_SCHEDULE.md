# Recovering fixed records from adjacent gaps

Worker w19, Erdős 592. This packet strengthens TREE_SCHEDULE_CERTIFICATE_VERIFIED.json. The static interleaving inputs now describe only the physical leaves, which incident games read them, the pairs' turns, final C exhaustion, and the two observed gap profiles.

A profile is a Boolean indicating existence of the first projected leaf, together with the list of heights between successive projected leaves. Crossing heights one, two and three extend the current block, start a new block, and start a new top group, respectively. For a nonempty root the initial opening is always three. W19GapTableDecoder.decode reconstructs the block counts. Its left-inverse proof covers every positive table, including any finite number of groups and any finite positive block sizes.

The Boolean is necessary for a root with no adjacent gaps. The empty root has Architect digits [0]. A single marked leaf has digits [1,0,0]. W19GapSchedule.empty_singleton checks both. For a larger example, the profile (true,[1,2,3,1]) decodes to the table [[2,1],[2]] and thus to Architect digits [2,1,1,0,0,1].

W19GapSchedule.acceptsGaps accepts the six observed physical signatures against the two assigned profiles. The projections on A both have the left profile, those on B have right then left, and those on C both have the right profile. For any legal chronological itinerary on those three finite physical trees, the conclusion gives an accepted W19ExactWord event word whose owner/mask list is exactly the given itinerary. The theorem derives all six Architect-record equalities itself. W19GapSchedule.triangle then applies the fixed-record root win to obtain three physical vertices with the requested payoffs.

The remaining existence question is to construct a legal physical schedule for general requested profiles. A proof for unrestricted adaptive wins additionally needs a reduction to covered fixed profiles or a strategy that directly handles their future choices.
