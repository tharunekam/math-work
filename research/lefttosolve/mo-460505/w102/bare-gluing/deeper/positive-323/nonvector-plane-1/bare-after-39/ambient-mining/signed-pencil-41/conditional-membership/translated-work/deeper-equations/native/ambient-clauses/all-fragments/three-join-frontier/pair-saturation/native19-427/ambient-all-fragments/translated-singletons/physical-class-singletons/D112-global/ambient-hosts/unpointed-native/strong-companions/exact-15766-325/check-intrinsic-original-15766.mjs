
function enumerate(plane,fixed,forbidden){
 const H=plane.slice().sort((a,b)=>a-b),index=new Map(H.map((a,i)=>[a,i]));
 function add(a,b){let out=0;for(let p=1;p<2187;p*=3)out+=p*((Math.floor(a/p)%3+Math.floor(b/p)%3)%3);return out;}
 const pm=x=>Math.min(x,add(x,x));
 const lines=new Set();for(let i=0;i<13;i++)for(let j=0;j<i;j++){
   let ix=[H[i],H[j],pm(add(H[i],H[j])),pm(add(H[i],add(H[j],H[j])))].map(x=>index.get(x));
   if(ix.includes(undefined))throw Error('not a vector host');lines.add(ix.reduce((m,x)=>m|(1<<x),0));
 }
 const L=[...lines];if(L.length!==13)throw Error('bad line count');let models=[];
 const bits=a=>{let n=0;while(a){a&=a-1;n++;}return n;};
 for(let short=0;short<8192;short++){if(bits(short)!==4||L.some(l=>bits(short&l)>2))continue;let long=8191^short,T=[];
  for(let line of L)for(let h=0;h<13;h++)if((line&(1<<h))&&((line^(1<<h))&long)===(line^(1<<h)))T.push({line,h,mask:line^(1<<h)});
  for(let i=0;i<T.length;i++)for(let j=0;j<i;j++)if(!(T[i].mask&T[j].mask))for(let k=0;k<j;k++){
    let entry=[T[i],T[j],T[k]];if((T[k].mask&(T[i].mask|T[j].mask))||L.some(l=>!entry.some(t=>t.line!==l&&(t.mask&l))))continue;
    for(let s=0;s<8;s++){let D=Array(13).fill(0);for(let t=0;t<3;t++){let z=H[entry[t].h];if(s&(1<<t))z=add(z,z);for(let q=0;q<13;q++)if(entry[t].mask&(1<<q))D[q]=z;}
      if(D.some((v,q)=>(fixed.has(H[q])&&fixed.get(H[q])!==v)||(forbidden?.(H[q],v))))continue;
      models.push({shorts:H.filter((x,i)=>D[i]===0),D});
    }
  }
 }
 return {axes:H,models};
}


function auditSteiner(axes,models){
 function add(a,b){let n=0;for(let w=1;w<2187;w*=3)n+=w*((Math.floor(a/w)%3+Math.floor(b/w)%3)%3);return n;}
 const minus=x=>add(x,x),canonical=x=>Math.min(x,minus(x));
 const points=[0,...axes,...axes.map(minus)],pi=new Map(points.map((p,i)=>[p,i])),ai=new Map(axes.map((p,i)=>[p,i])),n=points.length;let tris=0;
 for(const mode of models){
   const join=new Uint8Array(27*27);for(let x=0;x<n;x++)for(let y=0;y<n;y++)if(x!==y){let d=canonical(add(points[x],minus(points[y]))),v=mode.D[ai.get(d)],z=pi.get(add(v,minus(add(points[x],points[y]))));
     if(z===undefined||z===x||z===y)throw Error('bad Steiner join');join[27*x+y]=z;}
   for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b){let c=join[27*a+b];if(join[27*a+c]!==b||join[27*b+a]!==c)throw Error('Steiner symmetry');}
   let tableTriangles=0;for(let x=1;x<n;x++)for(let y=x+1;y<n;y++){if(join[x]===y)continue;tableTriangles++;let pool=[0,x,y],bits=1|(1<<x)|(1<<y);
    for(let j=1;j<pool.length&&pool.length<n;j++)for(let k=0;k<j;k++){let z=join[27*pool[j]+pool[k]];if(!(bits&(1<<z))){pool.push(z);bits|=1<<z;}}
    if(pool.length!==n)throw Error('triangle generated only '+pool.length);}
   if(tableTriangles!==312)throw Error('triangle coverage');tris+=tableTriangles;
 }return {local_tables:models.length,Steiner_ordered_joins_checked:models.length*27*26,normalized_nonline_triangles:tris};
}
import fs from "node:fs";
const data=JSON.parse(fs.readFileSync(process.argv[2]));
const H=data.projective_directions_H15766;
const all=enumerate(H,new Map(),null),native=enumerate(H,new Map([[15,255]]),null);
function eq(x,y){if(JSON.stringify(x)!==JSON.stringify(y))throw Error("verification mismatch");}
eq(all.models.length,data.count_local_models);eq(native.models.length,data.models_after_D15_255);
eq(auditSteiner(H,all.models),data.all_local_Steiner_and_plane_verification);
eq(auditSteiner(H,native.models),data.after_D15_verification);
const a=H.indexOf(889),b=H.indexOf(255),see=native.models.filter(r=>r.D[a]===261);
eq(see.length,data.models_after_D889_261);
const parts={};for(let r of see){let q=r.shorts.join(",");(parts[q]??=[]).push(r.D[b]);}
eq(Object.entries(parts).map(([s,v])=>({short_axes:s.split(",").map(Number),allowed_D255:v})),data.each_short_set_and_its_D255_values);
const channel=native.models.filter(r=>[1357,1895].includes(r.D[b]));
eq(channel.length,data.D255_1357_or_1895.count);
eq([...new Set(channel.map(r=>r.D[a]))].sort((u,v)=>u-v),data.D255_1357_or_1895.allowed_D889);
const both=see.filter(r=>[1357,1895].includes(r.D[b]));
eq(both.length,data.bare_intersection.number_local_tables);
for(let r of both)eq(r.shorts,data.bare_intersection.forced_short_axes);
for(let r of see){let positives=0;for(let [s,t] of data.short_equivalence_pairs_under_D889_261){const x=r.shorts.includes(s),y=r.shorts.includes(t);eq(x,y);if(x)positives++;}eq(positives,2);}
console.log(JSON.stringify({tables:all.models.length,known_original:native.models.length,D889_261:see.length,qualified_quadrangle325:both.length,complete_triangle_tests:data.all_local_Steiner_and_plane_verification.normalized_nonline_triangles}));
