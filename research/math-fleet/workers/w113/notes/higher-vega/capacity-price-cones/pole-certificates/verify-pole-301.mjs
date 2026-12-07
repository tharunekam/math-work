import {readFileSync} from 'node:fs';
import {physicalAdj,blocks,verifySeedForest} from '../generate-price-forest.mjs';
function verify(pkg,adj,B,source){
const ok=(c,msg)=>{if(!c)throw Error(msg);},I=27136,J=38144,G=[7,56,192],neigh=[11,9,13];
ok(pkg.target===65535&&JSON.stringify(pkg.sites)===JSON.stringify(Array.from({length:16},(_,i)=>i)),'full original target');
ok(pkg.orbits[301]===65536*I+255&&pkg.orbits[296]===65536*I,'physical orbit numbers');
const rep=source.residuals.find(r=>r.I===I&&r.U===255);ok(rep&&B.max.includes(J),'positive original strict seed and opposite owner row');
const independent=m=>adj.every((a,i)=>!(m>>i&1)||!(a&m));
ok((I|J)===65280&&(I&J)===0&&independent(I)&&independent(J),'exterior partition');
for(let i=0;i<8;i++)for(let j=0;j<8;j++){const d=(j-i+8)%8;ok((adj[i]>>j&1)===+(d>=3&&d<=5),'Wagner edge');}
const cs=B.choices(I,1,10),fail=B.fail(I,255),owner=B.owner(I),mask=v=>v.reduce((s,x,i)=>s|(x<0?1<<i:0),0);
ok(owner.some(row=>row.every((x,j)=>x===((I>>j&1)-(J>>j&1)))),'A >= opposite side');
ok(B.base.some(row=>row.every((x,j)=>x===2-5*(I>>j&1))),'A <= 2/5');
const guards=[];for(let i=0;i<3;i++){ok(independent(G[i]),'independent full group');
 for(let g=0;g<8;g++)if(G[i]>>g&1)ok((adj[g]&I)===(1<<neigh[i]),'original group price');
 const row=cs.find(([p])=>p===G[i]);ok(row&&row[2]===1<<neigh[i],'eligibility group');
 ok(row[1].every((x,j)=>x===100*(2*(I>>j&1)-(j===neigh[i]?1:0))-60),'eligibility guard');
 const r=fail.find(v=>(mask(v)&G[i])===G[i]);ok(r,'maximal extension of independent group');guards.push(mask(r)&255);}
const ident=(a,b)=>ok(JSON.stringify(a)===JSON.stringify(b),'coefficient identity');
function add(p,q){return Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0)+(q[i]||0));}
function mul(p,q){const v=Array(p.length+q.length-1).fill(0);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)v[i+j]+=p[i]*q[j];return v;}
const v=[0,0,2],l=[2,-7,6],u=add([1],add(v.map(x=>-5*x/2),mul(v,v).map(x=>9*x/2)));
ident(add(l,u.map(x=>-x)),[1,-7,11,0,-18]);
ident(mul([-1,12],[-1,8]),[1,-20,96]);ident(mul([1,-7],[1,22]),[1,15,-154]);
ident(add([4],mul([3,9],[1,-1]).map(x=>-x)),[1,-6,9]);
ok(625-7*125+11*25-18===7 && -7*5+22<0,'endpoint and monotonicity');
return {status:'verified',original_target:pkg.target,physical_source_forest_stats:source.stats,closed_orbit:301,owner:I,eligible:255,linearly_certified_partial_orbit:296,
 original_group_masks:G,exact_original_prices:neigh,original_failed_independent_extensions:guards,core_adjacency_pairs:64,
 small_radius_interval:['1/10','1/8'],strict_polynomial_margin:'7/625',large_radius_interval:['1/8','1/2'],partial_296_radius_upper:'1/7'};
}
const pkg=JSON.parse(readFileSync(new URL('../65535-price-forest.json',import.meta.url),'utf8'));
const adj=physicalAdj();
console.log(JSON.stringify(verify(pkg,adj,blocks(pkg,adj),verifySeedForest(pkg,adj)),null,2));
