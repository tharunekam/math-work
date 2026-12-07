'use strict';
function direct(n){
 const mod=t=>(t%n+n)%n,rank=new Int32Array(n*n);rank.fill(-1);
 function bez(a,b){if(!b)return [a,1,0];const [g,x,y]=bez(b,a%b);return [g,y,x-Math.floor(a/b)*y];}
 const rows=[];
 for(let a=0;a<n;a++)for(let b=0;b<n;b++){const [g,x,y]=bez(a,b),[h,u]=bez(g,n);if(h!==1)continue;rank[a*n+b]=rows.length;rows.push([a,b,mod(-y*u),mod(x*u)]);}
 const key=(aa,bb,cc,dd)=>{const a=mod(aa),b=mod(bb),i=rank[a*n+b];if(i<0)throw Error('row');const r=rows[i];return i*n+mod(r[3]*cc-r[2]*dd);};
 const dist=new Uint8Array(rows.length*n);dist.fill(255);const id=key(1,0,0,1),q=new Uint32Array(dist.length);let count=1,read=0,D=0;q[0]=id;dist[id]=0;
 while(read<count){const z=q[read++],t=z%n,[a,b,c0,d0]=rows[Math.floor(z/n)],c=mod(c0+a*t),d=mod(d0+b*t),h=dist[z];
  for(const y of [key(b,-a,d,-c),key(-b,a,-d,c),key(a,b+a,c,d+c),key(a,b-a,c,d-c)])if(dist[y]===255){q[count++]=y;dist[y]=h+1;D=Math.max(D,h+1);}
 }if(count!==dist.length)throw Error('signed coverage');
 const twins=new Uint32Array(count), proj=new Uint8Array(count);
 const ne=z=>{const v=z%n,[a,b,c0,d0]=rows[Math.floor(z/n)],c=mod(c0+a*v),d=mod(d0+b*v);
  return [key(b,-a,d,-c),key(a,a+b,c,c+d),key(a,b-a,c,d-c)];};
 for(const z of q){const v=z%n,[a,b,c0,d0]=rows[Math.floor(z/n)],c=mod(c0+a*v),d=mod(d0+b*v);
  twins[z]=key(-a,-b,-c,-d);proj[z]=Math.min(dist[z],dist[twins[z]]);}
 const chart=z=>Math.min(z,twins[z]);const X=new Set(),Y=new Set(),out=new Set(),in1=new Set(),in2=new Set(),singles=[];
 let P=0,T=0;
 for(const z of q){if(dist[z]===D-1)P++;if(dist[z]!==D)continue;T++;if(proj[z]===D){X.add(chart(z));continue;}
  const v=z%n,[a,b,c0,d0]=rows[Math.floor(z/n)],c=mod(c0+a*v),d=mod(d0+b*v);
  if(a!==n-1||d!==n-1||c!==0)throw Error('nontranslation split');const k=Math.min(b,n-b),sign=n-b<=b?1:-1;
  if(dist[twins[z]]!==k||D-k<1||D-k>2)throw Error('split excess');singles.push({z,k,sign,def:D-k});}
 let twiceE=0;for(const x of X)for(const z of ne(x)){if(X.has(chart(z)))twiceE++;else Y.add(chart(z));}
 if(twiceE%2||T!==2*X.size+singles.length)throw Error('site count');
 const tr=(k,sign,negative=false)=>negative?key(-1,-sign*k,0,-1):key(1,sign*k,0,1);
 let s1=0,s2=0,c=0,i1=0,nonwrap=singles.every(s=>s.k>=2&&2*(s.k+1)<n);
 if(nonwrap)for(const s of singles){const {k,sign,def}=s;
  if(def===1){s1++;Y.add(chart(s.z));const a=tr(k-1,sign,true);if(dist[a]!==D){if(dist[a]!==D-1)throw Error('inward');in1.add(a);i1++;}}
  else{s2++;const a=tr(k+1,sign,true),y=chart(a);if(proj[a]!==D-1)throw Error('outward');Y.add(y);if(dist[a]!==D){out.add(y);c++;}
   const w=tr(k-1,sign,true);if(dist[w]!==D-1)throw Error('second inward');in2.add(w);}}
 for(const z of q)if(proj[z]===D-1)Y.add(chart(z));
 let H=0;for(const y of Y)H+=ne(y).filter(z=>proj[z]===D-1).length;
 if(H%2)throw Error('horizontal edges');
 if(nonwrap){for(const y of Y){if(proj[y]!==D-1)throw Error('lower layer');
  const heights=ne(y).map(z=>proj[z]),down=heights.filter(x=>x===D-2).length;
  if(down<1+Number(out.has(y)))throw Error('two descending edges');}
  if(c!==out.size||in1.size!==i1||in2.size!==s2)throw Error('split collision');}
 const t=X.size,E=twiceE/2,s=singles.length;
 const lower=nonwrap?2*Math.ceil((3*t-2*E+H+c)/2)-s1+s2+i1:null;
 if((nonwrap&&P<lower)||P+2*E-H<2*Math.ceil(3*t/2))throw Error('signed horizontal comparison '+[n,P,t,E,H,c,s]);
 return {n,D,t,s,T,P,E,nonwrap,Eprev:H/2,q:Y.size,c:nonwrap?c:null,s1:nonwrap?s1:null,s2:nonwrap?s2:null,i1:nonwrap?i1:null,lower};
}
module.exports={direct};