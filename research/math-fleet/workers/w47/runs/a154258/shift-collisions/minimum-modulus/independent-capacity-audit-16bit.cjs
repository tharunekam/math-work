// Independent 16-bit table-based audit of pinned finite cover certificate. No imports of original generator or replay.
const fs = require('fs');
const audit = function(profiles,cert) {
 const {N,options}=profiles;
 if(N!==cert.sample||options.length!==cert.options||cert.budget!==9)throw Error("header");
 const pop16=new Uint8Array(65536);for(let i=1;i<65536;i++)pop16[i]=pop16[i>>1]+(i&1);
 const W=Math.ceil(N/16), full=Array(W).fill(65535);full[W-1]=(1<<(N%16||16))-1;
 const data=options.map(o=>{const n=BigInt("0x"+o.m);if(n>>BigInt(N))throw Error("mask out of range");let words=Array.from({length:W},(_,i)=>Number((n>>BigInt(16*i))&65535n));if(words.reduce((s,x)=>s+pop16[x],0)!==o.n)throw Error("pop mismatch");return {label:o.label,words}});
 const seen=new Set(), slack={}, depths={}, stats={branches:0,leaves:0,capacities:0,minimum_slack:Infinity,maximum_depth:0};
 function visit(i,u,k,allowed,depth){
  if(seen.has(i)||!cert.nodes[i])throw Error("node reuse or missing "+i);seen.add(i);
  const node=cert.nodes[i];const rem=u.reduce((s,x)=>s+pop16[x],0);stats.maximum_depth=Math.max(stats.maximum_depth,depth);
  if(node.kind==="capacity"){
    stats.leaves++;depths[depth]=(depths[depth]||0)+1;
    if(node.budget!==k||node.remaining!==rem||node.threshold<2||!Number.isSafeInteger(node.threshold))throw Error("leaf metadata");
    const weights=new Map(node.weights);if(weights.size!==node.weights.length)throw Error("duplicate label weight");
    for(const [l,w] of weights)if(!Number.isSafeInteger(l)||!Number.isSafeInteger(w)||w<0)throw Error("weight");
    const bound=k*node.threshold+[...weights.values()].reduce((s,w)=>s+w,0);
    if(bound!==node.bound||bound>=rem)throw Error("no capacity deficit");
    const d=rem-bound;slack[d]=(slack[d]||0)+1;stats.minimum_slack=Math.min(stats.minimum_slack,d);
    for(const j of allowed){const x=data[j];let count=0;for(let w=0;w<W;w++)count+=pop16[u[w]&x.words[w]];stats.capacities++;if(count>node.threshold+(weights.get(x.label)||0))throw Error("capacity violation "+i+" "+j);}
  }else if(node.kind==="branch"){
    stats.branches++;if(k<=0||!allowed.includes(node.choice))throw Error("illegal inclusion");const x=data[node.choice];
    visit(node.included,u.map((w,j)=>w&~x.words[j]),k-1,allowed.filter(j=>data[j].label!==x.label),depth+1);
    visit(node.excluded,u,k,allowed.filter(j=>j!==node.choice),depth+1);
  }else throw Error("unknown node");
 }
 visit(cert.root,full,cert.budget,data.map((_,i)=>i),0);
 if(seen.size!==cert.nodes.length)throw Error("unreachable nodes");
 return {...stats,visited:seen.size,slack_histogram:slack,depth_histogram:depths,accepted:true};
};
const profiles = JSON.parse(fs.readFileSync(process.argv[2] || 'ten-factor-profiles.json','utf8'));
const cert = JSON.parse(fs.readFileSync(process.argv[3] || 'ten-factor-certificate.json','utf8'));
console.log(JSON.stringify(audit(profiles,cert),null,2));
