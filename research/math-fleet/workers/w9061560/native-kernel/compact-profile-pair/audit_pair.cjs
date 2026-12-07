'use strict';
const fs=require('node:fs'), crypto=require('node:crypto'), path=require('node:path');
function auditPairRegion(source){
 const demand=(b,w)=>{if(!b)throw Error(w)},point=x=>1n<<BigInt(x),boards=new Map(),terms=new Map(),checked=new Set(),stack=new Set();
 const plusBlue=(s,x)=>({red:s.red,blue:s.blue|point(x)});
 function plusRed(s,x){let b=s.blue;for(const y of s.red)if(y!==x){const a=2*x-y,c=2*y-x,h=x+y;if(a>=0&&a<218)b|=point(a);if(c>=0&&c<218)b|=point(c);if(h%2===0)b|=point(h/2);}return{red:s.red.includes(x)?s.red:[...s.red,x].sort((a,b)=>a-b),blue:b};}
 function tokenize(s){const t=s.match(/"[^"]*"|0x[0-9a-f]+|[A-Za-z][A-Za-z_0-9]*|\d+|[\[\](),]/g)||[];demand(t.join("")===s.replace(/"[^"]*"|\s+/g,x=>x[0]==='"'?x:""),"unparsed syntax");return t;}
 for(const m of source.matchAll(/^private def board(\d+) : Board := (.+)$/gm)){
  const t=tokenize(m[2]);let i=0;
  function term(){const h=t[i++];if(h==="("){const s=term();demand(t[i++]===")","state group");return s;}
    if(h==="addRed"||h==="putBlue"){const s=term(),x=Number(t[i++]);demand(x>=0&&x<218,"out-of-board branch");return h==="addRed"?plusRed(s,x):plusBlue(s,x);}
    if(h==="boot"){const blue=BigInt(t[i++]);demand(t[i++]==="[","seed");const xs=[];while(t[i]!=="]"){xs.push(Number(t[i++]));if(t[i]!==",")break;i++;}demand(t[i++]==="]","seed marks");return xs.reduceRight((s,x)=>plusRed(s,x),{red:[],blue});}
    const b=boards.get(Number((/^board(\d+)$/.exec(h)||[])[1]));demand(b,"unbound preceding board "+h);return b;
  }const s=term();demand(i===t.length&&!boards.has(+m[1]),"incomplete board");boards.set(+m[1],s);
 }
 for(const m of source.matchAll(/^private theorem node(\d+) : Dead board(\d+) :=\n  (.+)$/gm)){
  demand(m[1]===m[2]&&boards.has(+m[1])&&!terms.has(+m[1]),"theorem type binding");const t=tokenize(m[3]);let i=0;
  function term(){const h=t[i++];if(h==="("){const e=term();demand(t[i++]===")","term group");return e;}
    if(h==="both")return{tag:h,x:Number(t[i++]),l:term(),r:term()};if(h==="terminal")return{tag:h,w:Number(t[i++])};
    if(h==="finish"){const depth=Number(t[i++]),digits=t[i++];demand(/^(?:0x[0-9a-f]+|[0-9]+)$/.test(digits),"Nonliteral original guard");return{tag:"finish",depth,tape:BigInt(digits)};}
    const z=/^node(\d+)$/.exec(h);demand(z,"bad part reference");return{tag:"part",n:Number(z[1])};
  }const e=term();demand(i===t.length,"extra term");terms.set(+m[1],e);
 }
 let packets=0,windows=0,branches=0,terminal=0;
 function walk(s,fuel,t){demand(fuel>0,"exhausted compressed check");const w=Number(t&4095n);t>>=12n;const a=w&255,d=(w>>8)+1;demand(a+14*d<218,"ineligible window");windows++;
   for(let k=0;k<15;k++){const x=a+k*d;if(s.blue&point(x))continue;t=walk(plusRed(s,x),fuel-1,t);s=plusBlue(s,x);}return t;
 }
 function find(n,s){demand(!stack.has(n)&&terms.has(n),"circular or unknown theorem");const b=boards.get(n);demand(b.blue===s.blue&&String(b.red)===String(s.red),"semantic state mismatch "+n);if(checked.has(n))return;stack.add(n);evalOne(terms.get(n),s);stack.delete(n);checked.add(n);}
 function evalOne(e,s){if(e.tag==="part"){find(e.n,s);return;}if(e.tag==="both"){branches++;evalOne(e.l,plusRed(s,e.x));evalOne(e.r,plusBlue(s,e.x));return;}if(e.tag==="terminal"){const a=e.w&255,d=(e.w>>8)+1;demand(a+14*d<218,"invalid terminal");for(let i=0;i<15;i++)demand((s.blue&point(a+i*d))!==0n,"terminal has open site");terminal++;return;}
  packets++;demand(walk(s,e.depth,e.tape)===0n,"unconsumed original numeric guard");
 }
 find(0,boards.get(0));demand(checked.size===terms.size&&boards.size===terms.size,"unused proof objects");
 return {actual_lean_declarations:checked.size,explicit_branches:branches,literal_packets:packets,packed_windows:windows,explicit_terminal_windows:terminal,total_windows:windows+terminal};
}
function verify(src,m) {
 const bytes=Buffer.from(src,'utf8');
 if(bytes.length!==m.source_bytes||crypto.createHash('sha256').update(bytes).digest('hex')!==m.source_sha256)throw Error('Proof bytes differ from manifest');
 const rows=[];
 for(const [profile,name] of [[12,'P80FastCompact'],[14,'LastEvenBlueCompact']]){
  const ns='OMA.W315FirstRed.Window.Fast.'+name,s='namespace '+ns+'\n',e='end '+ns;
  if(src.split(s).length!==2||src.split(e).length!==2)throw Error('Expected one proof region '+profile);
  const region=src.split(s)[1].split(e)[0],r={profile,...auditPairRegion(region)},old=m.profiles[profile];
  if(r.actual_lean_declarations!==old.contracted_opaque_lemmas||r.total_windows!==old.independently_checked_geometric_windows||r.explicit_branches!==old.explicit_binary_branches||r.literal_packets!==old.exact_ground_guards)throw Error('Retained trace mismatch '+profile);
  rows.push(r);
 }
 return rows;
}
if(require.main===module){ const d=process.argv[2]||__dirname,m=JSON.parse(fs.readFileSync(path.join(d,'manifest.json'),'utf8'));const rows=verify(fs.readFileSync(path.join(d,m.source),'utf8'),m);if(JSON.stringify(rows)!==JSON.stringify(m.source_term_replay.results))throw Error('Replay summary differs');process.stdout.write(JSON.stringify(rows)+'\n'); }
module.exports=verify;
