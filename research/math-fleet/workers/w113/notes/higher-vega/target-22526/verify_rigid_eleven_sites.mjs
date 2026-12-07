import { readFileSync } from 'node:fs';

function verify(packet) {
 const index=n=>Array.from({length:n},(_,i)=>i);
 function A(d) {return index(3*d-1).map(i=>index(3*d-1).reduce((s,j)=>s|((d<=Math.abs(i-j)&&Math.abs(i-j)<=2*d-1)<<j),0));}
 function vega(d){const c=3*d-1,N=c+8,G=Array(N).fill(0);function put(x,y){G[x]|=1<<y;G[y]|=1<<x;}
   for(let i=0;i<c;i++)for(let j=i+d;j<=Math.min(i+2*d-1,c-1);j++)put(i,j);
   for(let i=0;i<c;i++){let p=Math.floor(i/d);put(i,c+p);put(i,c+3+p);}
   for(let j=0;j<6;j++){put(c+j,c+(j+1)%6);put(c+j,c+6+j%2);}
   put(c+6,c+7);return G;}
 const V=vega(3),target=vega(2),F3=A(3),F4=A(4),assert=x=>{if(!x)throw Error('original graph audit failed');};
 const literal=[[0,2],[0,3],[1,3],[1,4],[2,4],[0,5],[0,8],[1,5],[1,8],[2,6],[2,9],[3,6],[3,9],[4,7],[4,10],[5,6],[6,7],[7,8],[8,9],[9,10],[5,10],[5,11],[7,11],[9,11],[11,12],[6,12],[8,12],[10,12]];
 const L=Array(13).fill(0);for(const [a,b]of literal){L[a]|=1<<b;L[b]|=1<<a;}
 assert(L.every((v,i)=>v===target[i]&&v===packet.vega13_adjacency[i]));
 function possible(S,G){
   const all=2**G.length-1,colors=Array(S.length).fill(-1);let calls=0;
   function visit(left){calls++;if(!left)return true;let best=-1,dom=0,bsize=100;
    for(let i=0;i<S.length;i++)if(colors[i]===-1){let allowable=all;for(let j=0;j<S.length;j++)if(colors[j]>=0&&(V[S[i]]>>S[j]&1))allowable&=G[colors[j]];
     if(!allowable)return false;let size=0;for(let z=allowable;z;z&=z-1)size++;if(size<bsize){best=i;dom=allowable;bsize=size;}}
    for(let z=dom;z;z&=z-1){colors[best]=31-Math.clz32(z&-z);if(visit(left-1))return true;colors[best]=-1;}return false;}
   return [visit(S.length),calls];}
 let result={};for(const [kk,rows]of Object.entries(packet.targets)){let s=+kk,full=index(16).filter(i=>s>>i&1);assert(rows.length===full.length);let positives=0,other=0,rejections=[];
   for(let t=0;t<rows.length;t++){let row=rows[t],sites=full.filter(i=>i!==full[t]);assert(row.deleted===full[t]&&row.sites.join(',')===sites.join(',')&&row.support===s-(1<<full[t]));let G=row.target==='Vega13'?target:F4,edges=0;
    for(let i=0;i<sites.length;i++){assert(row.image[i]>=0&&row.image[i]<G.length);for(let j=0;j<i;j++)if(V[sites[i]]>>sites[j]&1){edges++;assert(G[row.image[i]]>>row.image[j]&1);}}
    assert(edges===row.physical_edge_count);if(row.target==='Vega13'){positives++;continue;}other++;assert(new Set(row.image).size===11);
    let first=possible(sites,target),second=possible(sites,F3);assert(!first[0]&&!second[0]);rejections.push([row.deleted,first[1],second[1]]);}
   result[kk]={Vega13:positives,A4:other,negative_backtrack_calls:rejections};}
 let edges=0;for(let d=2;d<=100;d++)for(let i=1;i<=3*d-2;i++)for(let j=i+d;j<=Math.min(3*d-2,i+2*d-1);j++){let u=i-1-Math.floor(i/d),v=j-1-Math.floor(j/d);assert(u>=0&&v<3*d-4&&v-u>=d-1&&v-u<=2*d-3);edges++;}
 return {deletions:result,canonical_Vega13_edges:literal.length,fold_indices:[2,100],fold_edge_images:edges};}

function physicalA4() {
 const size=11,d=4;let count=0,policies=0,many=0,small=0,large=0;let rand=1371411,hist={};
 for(let k=0;k<114;k++){
  function rnd(){rand=(Math.imul(1664525,rand)+1013904223)>>>0;return rand;}
  let w=Array.from({length:size},(_,i)=>k===0?1:((rnd()>>>10)%13+1)*(k%3===1&&i<4?4:1));
  let W=w.reduce((a,b)=>a+b,0),lo=Math.min(...w),alpha=Math.max(...w.map((_,i)=>Array.from({length:d},(_,j)=>w[(i+j)%size]).reduce((a,b)=>a+b,0)));
  if(5*alpha===2*W)many++;else if(5*alpha<2*W)small++;else large++;
  let best=Infinity,hits=0;for(let mask=0;mask<2**size;mask++){
   let y=w.map((v,j)=>(mask>>j&1)?2*v:0),r=W-y.reduce((a,b)=>a+b,0);if(r<0)continue;
   for(let j=0;j<size;j++)if(!(mask>>j&1)&&0<=r&&r<=2*w[j]){
    y[j]=r;let E=0;for(let a=0;a<size;a++)for(let b=0;b<a;b++)if(a-b>=4&&a-b<=7)E+=y[a]*y[b];
    best=Math.min(best,E);y[j]=0;hits++;
   }}
  if(!Number.isFinite(best)||50*25*best>(10*W-3*(d-2)*lo)**2)throw Error('quantitative sparse half failed');
  // y is doubled occupancy. The comparison is best/(4W²) <= [(10W-3(d-2)lo)/(5W)]²/200.
  count++;policies+=hits;
 }
 return {positive_profiles:count,half_endpoint_records:policies,alpha_below_two_fifths:small,alpha_at_two_fifths:many,alpha_above_two_fifths:large};
}

const packet = JSON.parse(readFileSync(new URL('./Rigid-eleven-site-maps.json', import.meta.url), 'utf8'));
console.log(JSON.stringify({ maps: verify(packet), quantitative_A4: physicalA4() }, null, 2));
