{
  "schema": "w67-order14-literature-and-necessary-conditions-v1",
  "audited_utc": "2026-12-05T14:06:00Z",
  "target": "Erdos712.erdos_712",
  "finite_instance": "Hypergraph.cliqueExtremalNumber 14 3 4",
  "conclusions": {
    "finite_alternatives": [
      220,
      221
    ],
    "covering_alternatives": [
      143,
      144
    ],
    "equivalence": "C(14,11,10) = T(14,4,3) = choose(14,3) - ex(14;K_4^3)",
    "proof_of_interval": "Turán's 5,5,4 cyclic construction attains 220 edges. Summing the 14 deletion sizes gives 11e ≤ 14·174, where ex(13;K_4^3)=174 is a historical result.",
    "scope": "No settling theorem was identified in the sources checked. A negative search and tables of constructions cannot certify priority or nonexistence of later results."
  },
  "primary_and_followup": [
    {
      "source": "https://repository.rit.edu/theses/651/",
      "work": "Jing Zou, Computational techniques in Turan problems (1992, MSc thesis, Rochester Institute of Technology).",
      "result": "The author reports determining T(13,4,3) and confirming T(10..12,4,3). The fourteen-vertex lower bound in the abstract concerns T(14,5,3).",
      "access": "Repository record/primary abstract read; PDF fetch restricted."
    },
    {
      "source": "https://doi.org/10.1007/BF01929486",
      "work": "A. Sidorenko, What we know and what we do not know about Turán numbers (1995), section 7 and reference 37.",
      "result": "Attributes verification at n≤9 to Katona, Nemetz, Simonovits; n=10 to Stanton and Bate; n=11..13 to Radziszowski and Zou. The last is cited as personal communication."
    },
    {
      "source": "https://pi.math.cornell.edu/~froh/turanconj.pdf",
      "doi": "https://doi.org/10.37236/861",
      "work": "Andrew Frohmader, More Constructions for Turán's (3,4)-Conjecture (2008), pp. 2, 21–23 of the author preprint.",
      "result": "Reports verification through 13 by T. H. Spencer, On the size of independent sets in hypergraphs (Marshall Hall Conference proceedings, Wiley 1993, pp. 263–273). Construction 2.1 gives 108 nonisomorphic examples when n=13. Completeness at n=13 is not asserted.",
      "download_sha256": "3f10060770864c3cea56c835e6ad23cbcb5f032796b1558399c679dd993d7d1c"
    },
    {
      "source": "https://zenodo.org/records/24119701",
      "work": "Daniel Gordon, La Jolla Coverings Repository, 1.2.1 (2026-11-10).",
      "result": "Official description of final data limits strength to t≤8. Direct C(14,11,10) has strength 10."
    },
    {
      "source": "https://lottodesigns.altervista.org/FilesHTML/Table=v,03,03,04.html",
      "work": "Original Lotto Designs table k=3,t=3,m=4",
      "result": "14-row gives a 144-block partition construction dated 2018-06-16 and a lower bound of 140 attributed to Bate (1978). The latter is weaker than 143 from the known ex(13).",
      "raw_table_sha256": "cabc939bb6bb5708d08a639129a4de484fdd2c122e30661241069266131f93e8",
      "blocks_source": "https://lottodesigns.altervista.org/FilesTXT/V14/14,03,03,04%20combs.txt",
      "raw_blocks_bytes": 1440,
      "raw_blocks_sha256": "81bf81fd84c1fe486fcab5f44e9b1fb06f1269df0b3f7f5d144c7e4984fcb1dd",
      "independent_validation": "144 unique triples covered every one of 1,001 four-sets. Their 144 point-complements were 11-subsets covering every one of 1,001 ten-sets."
    },
    {
      "source": "https://www.coveringrepository.com/systems.aspx",
      "work": "Current Covering Repository public search form",
      "observed": [
        {
          "vktm": [
            14,
            3,
            3,
            4
          ],
          "row": "14 03 03 04 144 Known design, rebuilt by CR-Team 29/10/2018 Download FREE",
          "row_sha256": "4cd496bd4b6057773e83936650ec3c4ea012cff4910c063d3cc78d29c3227e07",
          "links": [
            "download_system.aspx?id=588"
          ],
          "download_error": "HTTP Error 403: Forbidden"
        },
        {
          "vktm": [
            14,
            11,
            10,
            10
          ],
          "row": null
        }
      ],
      "result": "The equivalent Turán-form row (v,k,t,m)=(14,3,3,4) gives 144 blocks assembled by CR-Team. Direct (14,11,10,10) did not return a parameter row. The CR-Team download request returned HTTP 403; the older site's independently checked witness is linked separately."
    },
    {
      "source": "https://oeis.org/A140462",
      "result": "At n=14 gives 220 as the formula of Frohmader’s Conjecture 1.2. This is not an exact finite optimality certificate."
    }
  ],
  "consequences_if_221": {
    "degree_deficit": "δ_v = deg(v)−47 =174−|H−v|≥0, sum δ_v=5. At least 9 of 14 vertices have degree 47 and an extremal 174-edge deletion. Nonnegative degree partitions are the seven partitions of five.",
    "pair_restriction": "|H−{u,v}|=127−δ_u−δ_v+d_uv≤136, hence d_uv≤9+δ_u+δ_v.",
    "triple_restriction": "|H−{u,v,w}|=80−δ_u−δ_v−δ_w+d_uv+d_uw+d_vw−1_{uvw}≤102.",
    "nested_minima": [
      7,
      13,
      22,
      35,
      52,
      74,
      101,
      134,
      174,
      221
    ],
    "chain_explanation": "Orders 5 through 14. Each stage uses a largest vertex deletion, equivalent to choosing a minimum-degree vertex; its degree d=E−e enforces link degree at every old u ≥d−deg_old(u).",
    "frohmader_numeric": "All 108 members of explicitly parameterized Construction 2.1 pass independent tetrahedron-freeness and cardinality checks at 174; none extends via 47 link pairs with new minimum degree ≥47 in integer C++ search, 100,204 nodes total. The family’s completeness is unknown. This is a finite program output, not a kernel proof."
  },
  "sources_and_checkers": {
    "frohmader_order13.py": "1de8ff407552ecec309f4f7ca98d455a3dbd2455",
    "check_order14_links.cc": "7315e48132bf51b4c196aa1103f3d78187dda000",
    "frohmader_order13_extension_rows.json": "27cbf5ec99f830d2fdd7fb837e9af0211e859ead",
    "check_historical_cover.py": "cf20c8a03c868d1b78fe975a2d238923dc9cf0b5",
    "query_current_table.py": "e9ac684a365cddf6f613439c60188723901ee22b"
  }
}
