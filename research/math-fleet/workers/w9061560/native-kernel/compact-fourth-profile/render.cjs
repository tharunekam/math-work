'use strict';
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process'),crypto=require('node:crypto');
const core=require('../compact-terminal-profiles/render.cjs');

function composeFourth(role,reader,profile) {
 const goal=role.slice(role.indexOf("def red3 :"),role.indexOf("def red4 :"));
 if(!goal.startsWith("def red3 :")||!goal.includes("private theorem goal3 (closed3 : ClosedState 218 (red3, blue3))"))throw Error("Original fourth seed differs");
 const hx=Array.from({length:11},(_,i)=>"(hblue ⟨"+i+", by decide⟩)").join(" ");
 const rename=x=>x.replaceAll("OMA.W315FirstRed.Window.Fast.Compressed","OMA.W315FirstRed.Window.Fast.Compressed11");
 return "prelude\nimport GreenTerminalProfiles\n\nset_option exponentiation.threshold 1024\n\n/-! This last-four-profile consequence extends the P110 terminal certificate to a free site 78. The red-78 branch replays its complete original geometric tree. -/\n"+rename(reader)+"\n"+rename(profile)+"\nnamespace OMA.W315FirstRed.SourceH3\n"+goal+`
/-- The last three even sites 78, 80 and 82 are all unrestricted. -/
theorem four_terminal_profiles (c : Nat → Bool)
    (e108 : c 108 = true) (e110 : c 110 = true)
    (e97 : c 97 = false) (e103 : c 103 = false) (e109 : c 109 = false) (e217 : c 217 = false)
    (hblue : ∀ j : Fin 11, c (56 + 2 * j.val) = false) : Goal 218 c := by
  cases h78 : c 78 with
  | true =>
    exact goal3 OMA.W315FirstRed.Window.Fast.HuffmanProfile11.closed c e108 e110 e97 e103 e109 e217 ${hx} h78
  | false =>
    apply terminal_profiles c e108 e110 e97 e103 e109 e217
    intro j
    by_cases small : j.val < 11
    · exact hblue ⟨j.val, small⟩
    · have last : j.val = 11 := by omega
      rw [last]
      exact h78

#print axioms OMA.W315FirstRed.SourceH3.four_terminal_profiles
end OMA.W315FirstRed.SourceH3
`;
}

async function main(){
 const [base,roleArchive,output,manifestFile]=process.argv.slice(2);
 if(!manifestFile)throw Error('Usage: node render.cjs THREE_PROFILE_SOURCE PROFILE14_ARCHIVE OUTPUT MANIFEST');
 const m=JSON.parse(fs.readFileSync(manifestFile,'utf8')),hash=b=>crypto.createHash('sha256').update(b).digest('hex');
 if(hash(fs.readFileSync(base))!==m.import_source_sha256)throw Error('Imported prerequisite differs');
 const role=cp.execFileSync('tar',['-xOzf',path.resolve(roleArchive),'SeedRole3.lean'],{encoding:'utf8'});
 if(hash(Buffer.from(role,'utf8'))!==m.original_seed_role_sha256)throw Error('Original seed implication differs');
 const {out,terminal}=await core.certifiedTrace(m.profile);
 const bytes=Buffer.alloc(2*out.length);
 for(let i=0;i<out.length;i++)bytes.writeUInt16LE(out[i],2*i);
 if(out.length!==m.nodes||terminal!==m.terminal||hash(bytes)!==m.trace_sha256)throw Error('Geometric tree fingerprint differs');
 const book=core.dictionary([out]),p=core.renderer(m.profile,out,book,m.max_ground_nodes,m.opaque_region_characters);
 const replay=core.auditPrintedProfile(p.source,book);
 if(JSON.stringify(replay)!==JSON.stringify(m.source_term_replay))throw Error('Independent proof term replay differs');
 const s=Buffer.from(composeFourth(role,core.leanReader(book),p.source),'utf8');
 if(s.length!==m.source_bytes||s.length>524288||hash(s)!==m.source_sha256)throw Error('Whole fourth-profile source digest differs');
 fs.writeFileSync(output,s);console.log(JSON.stringify({...replay,bytes:s.length,sha256:hash(s)}));
}
if(require.main===module)main().catch(e=>{console.error(e);process.exitCode=1});
module.exports={composeFourth};
