# Prefix classes beyond the target cardinality

The completed ordinary searches for indices 27 through 29 use a prime prefix whose cardinality is one larger than the required prime-factor count. The existing completion interface requires the tail cardinality plus the observed prefix cardinality to equal the target, so it cannot express the final prefix class in those searches.

FlexiblePrefixCompletion proves the completion inequality with the truncated tail cardinality k minus the observed prefix cardinality. When the observed prefix already exceeds k, the required tail is empty and the prefix product divides the original positive number. FlexiblePrefixClassCoverage uses this interface in the same exact-prefix and sorted-sublist coverage proof.

Both new theorem sources contain zero placeholders. Native verification is pending. Earlier finite searches and the index-25 semantic file continue to use their original theorem interface.
