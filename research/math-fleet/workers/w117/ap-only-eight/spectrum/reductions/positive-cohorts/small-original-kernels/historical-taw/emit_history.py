"""Add signed binary decision-tree output to the pinned public tawSolver, without changing branching or propagation."""
import hashlib, pathlib, sys
p,q=map(pathlib.Path,sys.argv[1:])
data=p.read_bytes()
assert hashlib.sha256(data).hexdigest()=="52a1aed7029a9d4c2add42470d1d10642ae2e211b4732fa0ad7f5d78ca0af583"
s=data.decode()
def change(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
change("Pass sat_pass;",r'''Pass sat_pass;
std::ofstream proofstream;
unsigned long long proofwords = 0;
unsigned long long proofcap = 0;
void write_proof_word(const int x) {
  if (proofcap && proofwords >= proofcap) { proofstream.flush(); std::exit(124); }
  if (x <= -32768 || x > 32767) std::exit(2);
  const auto u = static_cast<std::uint16_t>(x);
  const char bytes[2] = {static_cast<char>(u & 255), static_cast<char>(u >> 8)};
  proofstream.write(bytes,2);
  if (!proofstream) std::exit(2);
  ++proofwords;
}
void write_split(const Lit x) {
  const auto v = static_cast<int>(var(x));
  write_proof_word(sign(x) == pos ? v : -v);
}
''')
change("if (push_unit_clause.contradiction()) goto only_neg_units;",
       "if (push_unit_clause.contradiction()) {write_proof_word(0); goto only_neg_units;}")
change("{const Lit y = branching_literal();","{const Lit y = branching_literal(); write_split(y);")
change("const Lit x = branching_literal();","const Lit x = branching_literal(); write_split(x);")
change("  set_output(argc, argv);",r'''  set_output(argc, argv);
  const char* const path = std::getenv("W117_TAW_TRACE");
  if (!path) return 2;
  proofstream.open(path, std::ios::binary|std::ios::out|std::ios::trunc);
  if (!proofstream) return 2;
  const char* const bound = std::getenv("W117_TAW_MAX_WORDS");
  if (bound) proofcap = std::strtoull(bound,nullptr,10);''')
q.write_text(s)
