import {readFileSync,writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {join} from 'node:path';
function replayNativeCycles(catalogue,maskRows,cycle,expected,prior,inflate){
 const V=2187,small=Array.from({length:81},(_,x)=>Array.from({length:81},(_,y)=>{let a=x,b=y,z=0,p=1;while(a||b){z+=((a+b)%3)*p;p*=3;a=a/3|0;b=b/3|0;}return z;}));
 const plus=(x,y)=>small[x%81][y%81]+81*small[x/81|0][y/81|0],op=Array.from({length:V},(_,x)=>plus(x,x)),rep=x=>Math.min(x,op[x]),diff=(x,y)=>plus(x,op[y]),rest=(x,y)=>[rep(plus(x,y)),rep(diff(x,y))];
 const pg=Array.from({length:V},(_,v)=>v).filter(x=>x>0&&x===rep(x)),enc=r=>r.reduce((s,c)=>3*s+c,0);
 const bose=catalogue.rows.flatMap(v=>[0,1,2].map(i=>3*enc(v)+i)),sums=catalogue.rows.map((x,i)=>3*enc(x)+catalogue.phases[i]),occupied=new Set;
 for(const u of bose)for(const v of bose)if(u!==v)occupied.add(rep(diff(u,v)));
 const native=catalogue.specification.map(([i,j,k])=>{const a=sums[i],b=sums[j],c=3*enc(catalogue.rows[k])+(catalogue.phases[k]+1)%3,s=plus(a,plus(b,c)),h=rep(s);
 const arms=[rep(diff(a,b)),rep(diff(a,c)),rep(diff(b,c))],line=[...arms,h];for(const x of line)occupied.add(x);return {s,h,arms,line};});
 const table=inflate(cycle.data),possible=inflate(expected.retained_metadata.bitmask_zlib_base64),before=inflate(prior.bitmask_zlib_base64);
 const or=new Uint8Array(before.length),prospective=new Uint8Array(before.length);
 let raw=0,rawLong=0,live=0,liveLong=0,matched=0,matchLong=0,priorLive=0;const bins=[],failure=[];
 for(const [i,base]of native.entries()){const seen=new Set(base.line),Gs=new Set(base.line),patterns=[],bits=inflate(maskRows[i].bitmaps.live_after_all);let rows=0,rawLocal=0;
  for(const r of pg)if(!seen.has(r)){const outside=[r,...base.line.flatMap(u=>rest(u,r))];for(const v of outside)seen.add(v);if(outside.some(v=>occupied.has(v)))continue;
   const H=[...base.line,...outside];if(new Set(H).size!==13||outside.some(v=>Gs.has(v)))throw Error('Incorrect quotient fibre');
   for(const v of base.arms)for(const a of outside)patterns.push({v,a,H});}
  patterns.sort((x,y)=>x.v-y.v||x.a-y.a);if(patterns.length*4!==maskRows[i].domain)throw Error('Native catalogue mismatch '+i);
  for(let j=0;j<patterns.length;j++){const {v,a,H}=patterns[j],U=[base.h,...rest(base.h,a)],T=[a,...rest(a,v)],short=H.filter(x=>!base.line.includes(x)&&!U.includes(x)&&!T.includes(x));
   if(short.length!==4)throw Error('Wrong local cap size');
   for(let k=0;k<4;k++){const b=4*j+k,live0=!!(bits[b>>3]&(1<<(b%8))),x=k>>1?op[a]:a,y=k&1?op[v]:v;
    const values=new Map([...base.arms.map(r=>[r,base.s]),...U.map(r=>[r,x]),...T.map(r=>[r,y]),...short.map(r=>[r,0])]);if(values.size!==13)throw Error('Wrong signed table');
    raw++;rawLocal++;let accept=live0;const t=values.get(1297);if(live0){priorLive++;for(const [a,s]of values){const id=V*a+s;prospective[id>>3]|=1<<(id%8);}}
    if(t){const u=values.get(rep(t)),w=values.get(rep(u)),L=[1297,...rest(1297,t)].sort((a,b)=>a-b),z=L.indexOf(rep(w)),encoded=table[V*t+u];if(!u||!w||z<0)throw Error('Invalid directed cycle');
     const pass=!!(encoded&(1<<(z*2+(w!==L[z]))));rawLong++;matched+=pass;if(live0){liveLong++;if(pass)matchLong++;else{failure.push([i,b+1,t,u,w]);accept=false;}}
    }if(accept){live++;rows++;for(const [d,s]of values){const id=V*d+s;or[id>>3]|=1<<(id%8);}}
   }}
  bins.push({support:i,canonical_rows:rawLocal,survivors:rows});
 }
 const gone=[];for(let j=0;j<or.length;j++){if(or[j]!==possible[j]||prospective[j]!==before[j])throw Error('Byte mismatch '+j);for(let i=0;i<8;i++)if(((prospective[j]&~or[j])>>i)&1){const k=j*8+i;gone.push([Math.floor(k/V),k%V]);}}
 if(JSON.stringify(gone)!==JSON.stringify(expected.removed_possible_cells)||JSON.stringify(failure)!==JSON.stringify(expected.newly_rejected))throw Error('Physical witness mismatch');
 if(raw!==167076||priorLive!==71975||live!==71971||rawLong!==540||matched!==113||matchLong!==113||liveLong!==117)throw Error('Unexpected totals');
 return {sample:323,method:'quotient by each native projective line, regenerate all 121 candidate vector planes before choosing the signed orientations',canonical_native_rows:raw,prior_native_models:priorLive,current_native_models:live,
  raw_models_activating_1297:rawLong,matched_raw_1297:matched,active_live_1297:liveLong,matched_live_1297:matchLong,invalidated_native_cycles:failure,lost_possible_cells:gone,full_old_and_new_upper_bytes_checked:or.length,both_ORs_identical_to_pinned_receipts:true,per_support:bins,ambient_solution:false};
}
const [pos,out]=process.argv.slice(2);if(!out)throw Error('Usage: node replay-native-1297-cycles.mjs POS OUTPUT.json');
const read=p=>JSON.parse(readFileSync(p,'utf8')),dir=join(pos,'template-bank','joint-independent','global-cap'),inflate=x=>inflateSync(Buffer.from(x,'base64'));
const audit=replayNativeCycles(read(join(pos,'nonvector-plane-1','translated-line-search','input.json')).catalogue,read(join(dir,'native-472735-masks.json')).per_support,read(join(pos,'short-domain','vector-1297-hole-projection.json')),read(join(dir,'native-71971-possible.json')),read(join(dir,'native-possible-472735.json')),inflate);
writeFileSync(out,JSON.stringify(audit)+'\n');console.log(JSON.stringify({old:audit.prior_native_models,new:audit.current_native_models,lost:audit.lost_possible_cells}));
