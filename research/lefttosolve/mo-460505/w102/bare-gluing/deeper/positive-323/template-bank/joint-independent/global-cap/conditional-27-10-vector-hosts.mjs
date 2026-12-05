// Enumerate conditional, nonnative projective planes of a 7-dimensional vector space over F3.
// Inputs use least representatives of the two nonzero vectors on each projective point.
export function ambient323() {
 const n=2187,A=new Uint16Array(n*n),opp=new Uint16Array(n),rep=new Uint16Array(n);
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)A[x*n+y]=(x+y)%3+3*A[(x/3|0)*n+(y/3|0)];
 const add=(x,y)=>A[x*n+y];for(let x=0;x<n;x++){opp[x]=add(x,x);rep[x]=Math.min(x,opp[x]);}
 const sub=(x,y)=>add(x,opp[y]);
 function lineKey(x,y){const a=rep[x],b=rep[y],c=rep[add(x,y)],d=rep[sub(x,y)];let u=a,v=b;if(u>v){u=b;v=a;}if(c<u){v=u;u=c;}else if(c<v)v=c;if(d<u){v=u;u=d;}else if(d<v)v=d;return n*u+v;}
 return {n,add,sub,opp,rep,lineKey};
}

export function intrinsic323(g) {
 const {add,sub,rep,lineKey}=g,dirs=[];for(let a=1;a<27;a++)if(rep[a]===a)dirs.push(a);
 const groups=new Map(),long=[];
 for(const a of dirs)for(const b of dirs)if(a<b){const key=lineKey(a,b);if(!groups.has(key))groups.set(key,[a,b,rep[add(a,b)],rep[sub(a,b)]].sort((x,y)=>x-y));}
 const lines=[...groups.values()];for(const L of lines)for(const hole of L){const axes=L.filter(d=>d!==hole).map(d=>dirs.indexOf(d)),bits=axes.reduce((n,a)=>n|(1<<a),0);long.push({hole,axes,bits});}
 const closed=lines.map(L=>L.reduce((n,a)=>n|(1<<dirs.indexOf(a)),0));const models=[];
 for(let i=0;i<long.length;i++)for(let j=0;j<i;j++){if(long[i].bits&long[j].bits)continue;for(let k=0;k<j;k++){
  const a=long[i].bits,b=long[j].bits,c=long[k].bits;if(c&(a|b))continue;
  if(closed.some(L=>[a,b,c].every(x=>(L&x)===x||(L&x)===0)))continue;
  models.push([i,j,k,8191^(a|b|c)]);
 }}
 if(dirs.length!==13||lines.length!==13||long.length!==52||models.length!==468)throw Error('incomplete ternary template partition');
 return {dirs,lines,long,models};
}

export function prescribed323(g,fragments) {
 const {n,add,sub,rep,lineKey}=g,one=new Int16Array(n).fill(-1),two=new Map();
 function impose(x,t){return x===undefined||x===-1||x===t?t:-2;}
 for(const P of fragments)for(let i=2;i<P.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
  const x=P[i],y=P[j],z=P[k],d=rep[sub(x,y)],e=rep[sub(y,z)],f=rep[sub(x,z)],t=add(x,add(y,z));
  if(d===e){if(t!==0)throw Error('invalid affine triple');one[d]=impose(one[d],0);continue;}
  const L=lineKey(d,e);let obligations=two.get(L);if(!obligations){obligations=new Map();two.set(L,obligations);}
  for(const axis of [d,e,f])obligations.set(axis,impose(obligations.get(axis),t));
 }
 return {one,two};
}

export function scanConditionalHosts(g,local,required,cat,fixed,possible,begin,end) {
 const {n,add,rep,opp,sub,lineKey}=g,{dirs,lines,long,models}=local,{one,two}=required;
 const {rows,phases,specification}=cat,point=(i,z)=>3*rows[i].reduce((a,b)=>3*a+b,0)+(phases[i]+z)%3;
 const native=new Uint8Array(n),knownHost=new Uint8Array(n);for(const d of fixed.space)knownHost[d]=1;
 for(const [i,j,k]of specification){const x=point(i,0),y=point(j,0),z=point(k,1);for(const d of [rep[sub(x,y)],rep[sub(x,z)],rep[sub(y,z)],rep[add(x,add(y,z))]])native[d]=1;}
 if(native.reduce((a,b)=>a+b,0)!==144)throw Error('catalogue native directions');
 if(!Number.isInteger(begin)||!Number.isInteger(end)||begin<0||begin>=end||end>925771)throw Error('invalid RREF interval');
 const envelope=new Uint8Array(possible.length),pow=[1,3,9,27,81,243,729],V=new Uint16Array(27),globalAxis=new Uint16Array(13),localIndex=new Uint8Array(n),requirements=new Int16Array(13);
 const legal=new Uint8Array(13*27),signs=new Uint8Array(52),used=new Uint8Array(52),counts={enumerated:0,disjoint_native:0,compatible_fixed_space:0,consistent_plane_intersections:0,possible_spaces:0,possible_unsigned_local_shapes:0,possible_signed_tables:0};
 const present=(d,t)=>{const k=n*d+t;return (possible[k>>3]>>(k&7))&1;},mark=(d,t)=>{const k=n*d+t;envelope[k>>3]|=1<<(k&7);};
 let index=0;const size=[0,1,1,2];
 for(let p=0;p<5;p++)for(let q=p+1;q<6;q++)for(let r=q+1;r<7;r++){
  const pivot=[p,q,r],freedom=[];for(let h=0;h<3;h++)for(let a=pivot[h]+1;a<7;a++)if(!pivot.includes(a))freedom.push([h,pow[a]]);
  const limit=3**freedom.length;if(index+limit<=begin||index>=end){index+=limit;continue;}
  for(let code=0;code<limit;code++,index++){
   if(index<begin||index>=end)continue;counts.enumerated++;
   const b=[pow[p],pow[q],pow[r]];let x=code;for(const [i,c]of freedom){b[i]+=(x%3)*c;x=x/3|0;}
   for(let j=1;j<27;j++){const h=j%3?0:j%9?1:2;V[j]=add(V[j-pow[h]],b[h]);}
   let crosses=false,inFixed=0;for(let j=0;j<13;j++){const axis=rep[V[dirs[j]]];if(native[axis]){crosses=true;break;}globalAxis[j]=axis;localIndex[axis]=j;inFixed+=knownHost[axis];}
   if(crosses)continue;counts.disjoint_native++;
   if(inFixed>1)continue;counts.compatible_fixed_space++;
   let conflict=false;for(let j=0;j<13;j++)requirements[j]=one[globalAxis[j]];
   for(const L of lines){const req=two.get(lineKey(V[L[0]],V[L[1]]));if(!req)continue;for(const [d,t]of req){
     const j=localIndex[d],before=requirements[j];if(t<0||(before!==-1&&before!==t)){conflict=true;break;}requirements[j]=t;
   }if(conflict)break;}
   if(conflict)continue;counts.consistent_plane_intersections++;
   let shortEligible=0;for(let j=0;j<13;j++){const d=globalAxis[j],need=requirements[j];for(let z=0;z<27;z++)legal[j*27+z]=(need===-1||need===V[z])&&present(d,V[z]);if(legal[j*27])shortEligible|=1<<j;}
   for(let i=0;i<long.length;i++){const {hole,axes:[a,b,c]}=long[i],other=opp[hole];signs[i]=(legal[27*a+hole]&legal[27*b+hole]&legal[27*c+hole])|((legal[27*a+other]&legal[27*b+other]&legal[27*c+other])<<1);}
   used.fill(0);let shortUsed=0,nTables=0;
   for(const [a,b,c,shorts] of models){if((shorts&shortEligible)!==shorts||!signs[a]||!signs[b]||!signs[c])continue;
    counts.possible_unsigned_local_shapes++;shortUsed|=shorts;used[a]=used[b]=used[c]=1;nTables+=size[signs[a]]*size[signs[b]]*size[signs[c]];
   }
   if(!nTables)continue;counts.possible_spaces++;counts.possible_signed_tables+=nTables;
   for(let j=0;j<13;j++)if(shortUsed&(1<<j))mark(globalAxis[j],0);
   for(let i=0;i<long.length;i++)if(used[i])for(const j of long[i].axes){const h=long[i].hole;if(signs[i]&1)mark(globalAxis[j],V[h]);if(signs[i]&2)mark(globalAxis[j],V[opp[h]]);}
  }
 }
 if(index!==925771||counts.enumerated!==end-begin)throw Error('RREF coverage');
 return {counts,envelope};
}
