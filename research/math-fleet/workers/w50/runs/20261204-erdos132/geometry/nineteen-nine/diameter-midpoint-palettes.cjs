'use strict';
/* Two disjoint diameters with both opposite-side equalities have the same
   midpoint: their endpoints form a parallelogram with equal diagonals.
   Its circumcircle has diameter D. Every other D-chord of this circle is
   another antipodal pair. Four such pairs are excluded at order nineteen,
   as proved in primary-four-midpoints-impossible.md. For K=9, cap=10, the nineteen-site hypotheses\n   additionally imply that every clean observer of four antipodal pairs\n   has two equal spokes (primary-four-midpoints-axial.md). */
function diameterRectangles(n,edges,K=9,cap=10){
 const id=Array.from({length:n},()=>Array(n).fill(-1));let at=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)id[i][j]=id[j][i]=at++;
 const masks=edges.map(([a,b])=>(1<<a)|(1<<b)),tests=[];for(let i=0;i<edges.length;i++)for(let j=i+1;j<edges.length;j++)if(!(masks[i]&masks[j])){
 const [a,b]=edges[i],[c,d]=edges[j];tests.push([i,j,id[a][c],id[b][d],id[a][d],id[b][c]]);}
 const pop=new Uint8Array(1<<n);for(let i=1;i<pop.length;i++)pop[i]=1+pop[i&(i-1)];
 const comp=[];for(let mask=1;mask<1<<(K-1);mask++){const seq=[];for(let j=1;j<K;j++)if(mask&(1<<(j-1)))seq.push(j);
 const partner=new Uint16Array(K);for(let j=0;j<seq.length;j++)partner[seq[j]]=1<<(seq[seq.length-1-j]-1);comp.push(partner);}
 const sumCache=new Map();function supports(A,B,C,D){const key=((A*1024+B)*1024+C)*1024+D;if(sumCache.has(key))return sumCache.get(key);let aok=0,bok=0;
 for(let x=A;x;x&=x-1)for(let y=B;y;y&=y-1){const a=x&-x,b=y&-y,l=Math.min(a,b),h=Math.max(a,b),between=(h-1)&~(2*l-1);
 if(C&l&&D&h||C&h&&D&l||C&(l-1)&&D&~(2*h-1)||D&(l-1)&&C&~(2*h-1)||C&between&&D&between){aok|=a;bok|=b;}}
 const v=[aok,bok];if(sumCache.size<120000)sumCache.set(key,v);return v;}
 return (dom,circles=[])=>{const parity=tests.filter(([, ,a,b,c,d])=>dom[a]===dom[b]&&!(dom[a]&(dom[a]-1))&&dom[c]===dom[d]&&!(dom[c]&(dom[c]-1)));if(!parity.length)return {ok:true,changed:false};
 const P=edges.map((_,i)=>i),rim=masks.slice();const root=i=>{while(P[i]!==i)i=P[i];return i;};function join(i,j){i=root(i);j=root(j);if(i===j)return false;P[j]=i;rim[i]|=rim[j];return true;}
 for(const [i,j]of parity)join(i,j);for(;;){let more=false;for(let i=0;i<P.length;i++)if(root(i)===i&&pop[rim[i]]>=4){for(const c of circles)if(pop[c&rim[i]]>=3&&(rim[i]|c)!==rim[i]){rim[i]|=c;more=true;}
 for(let j=0;j<P.length;j++)if(root(j)!==i&&(masks[j]&rim[i])===masks[j])more=join(i,j)||more;
 for(let j=i+1;j<P.length;j++)if(root(j)===j&&pop[rim[i]&rim[j]]>=3)more=join(i,j)||more;}if(!more)break;}
 let changed=false;const couplings=[],known=new Set();
 for(let i=0;i<P.length;i++)if(root(i)===i&&pop[rim[i]]>=4){if(pop[rim[i]]>=cap)return {ok:false,rule:'diameter-midpoint-circle'};let seen=0;const members=[];
 for(let j=0;j<P.length;j++)if(root(j)===i){if(seen&masks[j])return {ok:false,rule:'shared-pin-antipodes'};seen|=masks[j];members.push(j);}
 if(K===9&&cap===10&&members.length===4&&pop[seen]===8){for(let x=0;x<n;x++)if(!(seen&(1<<x))){
 const spokes=[];for(let a=0;a<n;a++)if(seen&(1<<a))spokes.push(id[a][x]);if(spokes.some(e=>dom[e]&256))continue;
 let left=-1,right=-1,count=0;outer:for(let a=0;a<spokes.length;a++)for(let b=0;b<a;b++)if(dom[spokes[a]]&dom[spokes[b]]){count++;left=spokes[a];right=spokes[b];if(count===2)break outer;}
 if(!count)return {ok:false,rule:'four-antipodal-pairs-axial'};
 if(count===1){const z=dom[left]&dom[right];if(dom[left]!==z||dom[right]!==z){dom[left]=dom[right]=z;changed=true;}}
 }}
 if(K===9&&cap===10&&members.length>=4)return {ok:false,rule:'four-concurrent-diameters'};
 for(const j of members){const [a,b]=edges[j];for(let x=0;x<n;x++)if(x!==a&&x!==b&&(rim[i]&(1<<x))){const e=id[a][x],f=id[b][x],tag=Math.min(e,f)*128+Math.max(e,f);if(!known.has(tag)){known.add(tag);couplings.push([e,f]);}}}
 for(let u=0;u<members.length;u++)for(let w=0;w<u;w++){const [a,b]=edges[members[u]],[c,d]=edges[members[w]];for(let x=0;x<n;x++)if(!(rim[i]&(1<<x))){const ee=[id[a][x],id[b][x],id[c][x],id[d][x]],v=ee.map(h=>dom[h]<<1),l=supports(...v),r=supports(v[2],v[3],v[0],v[1]);if(!l[0]||!r[0])return {ok:false,rule:'common-diameter-midpoint-sum'};
 for(const [k,m]of [...l,...r].entries()){const q=dom[ee[k]]&(m>>1);if(!q)return {ok:false,rule:'common-diameter-midpoint-sum'};if(q!==dom[ee[k]]){dom[ee[k]]=q;changed=true;}}}}
 }
 const allowed=couplings.map(()=>[0,0]);let count=0;for(const p of comp){const run=[];let ok=true;for(const [a,b]of couplings){let A=0,B=0;for(let v=dom[a];v;v&=v-1){const bit=v&-v,j=32-Math.clz32(bit),t=p[j];if(t&dom[b]){A|=bit;B|=t;}}if(!A){ok=false;break;}run.push([A,B]);}if(ok){count++;for(let i=0;i<run.length;i++){allowed[i][0]|=run[i][0];allowed[i][1]|=run[i][1];}}}
 if(!count)return {ok:false,rule:'diameter-circle-complement-ranks'};for(let i=0;i<couplings.length;i++)for(let j=0;j<2;j++){const h=couplings[i][j],m=dom[h]&allowed[i][j];if(!m)return {ok:false,rule:'diameter-circle-complement-ranks'};if(m!==dom[h]){dom[h]=m;changed=true;}}
 return {ok:true,changed};};}
module.exports={diameterRectangles};
