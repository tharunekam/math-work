import { readFileSync } from 'node:fs';
import { loadEnvironment } from './screen-required-1352.mjs';
export function checkTerminal(G,hosts,r) {
 const ensure=(p,s)=>{if(!p)throw Error(s);};
 function vec(x,y,sgn){let z=0,q=1;for(let i=0;i<7;i++,q*=3){const a=x%3,b=y%3;z+=q*((a+sgn*b+3)%3);x=Math.floor(x/3);y=Math.floor(y/3);}return z;}
 const canonical=x=>Math.min(x,vec(0,x,-1));
 const entries=hosts.map(k=>G.bank.get(k)),table=new Map();for(let d=1;d<G.N;d++)if(G.D[d]>=0)table.set(canonical(d),G.D[d]);
 if(r.kind==='signed'){const [d,t]=r.cell,idx=hosts.indexOf(r.host),n=d*G.N+t;ensure(idx>=0&&entries[idx].some(h=>h[0]===d&&h[1]===t),'unsupported signed premise');ensure((G.bans[r.input][n>>>3]>>(n&7))&1,'missing physical exclusion');return 0;}
 for(const host of entries)for(const [d,t] of host){if(table.has(d))ensure(table.get(d)===t,'signed value conflict');table.set(d,t);}
 ensure(r.kind==='exterior'||r.kind==='capacity','unknown terminal kind');
 const off=r.fragment*G.N,seen=new Set();for(let x=0;x<G.N;x++)if(G.flags[off+x]===1)seen.add(x);
 for(const [x,y,d,t,z] of r.joins){ensure(x!==y&&seen.has(x)&&seen.has(y),'unverified point membership');ensure(canonical(vec(x,y,-1))===d&&table.get(d)===t,'wrong lines');ensure(vec(vec(z,x,1),y,1)===t,'incorrect ternary sum');seen.add(z);}
 if(r.kind==='capacity'){ensure(r.points.length===28&&new Set(r.points).size===28&&r.points.every(x=>seen.has(x)),'missing 28-point contradiction');}
 else ensure(seen.has(r.outside)&&G.flags[off+r.outside]===2,'unverified plane exterior');
 return r.joins.length;
}

const G=loadEnvironment(),records=process.argv.slice(2).map(f=>JSON.parse(readFileSync(f,'utf8'))).sort((a,b)=>a.range[0]-b.range[0]);
const ids=G.nativeIds[19],out={rows:0,rejected:0,joins:0,unresolved:[]};for(const r of records){if(r.range[0]!==out.rows||r.range[1]!==out.rows+r.rows.length)throw Error('incomplete partition');for(const [id,result] of r.rows){if(ids[out.rows++]!==id)throw Error('unverified signed row identity');if(result.kind==='unresolved')out.unresolved.push(id);else{out.joins+=checkTerminal(G,['7:1352','19:'+id],result);out.rejected++;}}}if(out.rows!==ids.length)throw Error('unclassified interval');console.log(JSON.stringify(out));
