# Table support transport for finite-domain certificates

DomainSupport.lean supplies the geometric-table interface used by DomainTrace. A table names a finite collection of global edge positions and a finite set of admissible local rank assignments. Repeated global positions are supported.

The module proves that a physically admissible assignment belongs to the surviving rows, survives the domain filter, and contradicts an empty surviving table. The restriction checker accepts any next domain containing every supported colour. Its final theorem instantiates DomainTrace with a family of local tables whose validity has been proved geometrically.

The finite regression enumerated every two-position map, every binary table and every two-edge binary domain. All 1024 contexts passed. This includes 512 contexts with repeated positions and 512 admissible assignment checks. The regression also checked 586 empty-table rejections and every domain-subset conclusion.

The seven exported theorems have complete source proofs and await native Lean checking. Application to the ten- and eleven-endpoint searches still requires their exact geometric table-validity proofs and serialized propagation certificates.
