const maxSupport=25;
const V=Array.from({length:25},(_,i)=>i),mod=x=>(x%5+5)%5,pack=(x,y)=>mod(x)+5*mod(y);
const bits=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
const maps=[],neigh=V.map(()=>new Int32Array(5));
for(const a of V)for(const b of V)if(b!==a)neigh[a][mod((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2)]|=1<<b;
for(const shift of V)for(const scale of V.slice(1))for(const sign of [1,-1]){
 const p=V.map(i=>{const x=i%5,y=sign*(i/5|0),u=scale%5,v=scale/5|0;
  return 1<<pack(shift%5+x*u-2*y*v,(shift/5|0)+x*v+y*u);});
 const table=new Int32Array(5*32);
 for(let g=0;g<5;g++)for(let m=1;m<32;m++){
  const bit=m&-m;table[g*32+m]=table[g*32+(m^bit)]|p[5*g+31-Math.clz32(bit)];
 }
 maps.push(table);
}

const pop=bits,all=Array.from({length:maxSupport+1},()=>[]),seen=new Uint8Array(1<<22);
for(let mask=3;mask<1<<25;mask+=4){
 const s=pop(mask);if(s>maxSupport||seen[mask>>>3]&(1<<(mask&7)))continue;
 for(const p of maps){const x=p[mask&31]|p[32+(mask>>>5&31)]|p[64+(mask>>>10&31)]|p[96+(mask>>>15&31)]|p[128+(mask>>>20)];seen[x>>>3]|=1<<(x&7);}
 all[s].push(V.filter(z=>mask&(1<<z)));
}
const norm=(a,b)=>mod((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2),negAt=(v,w)=>pack(2*(v%5)-w%5,2*(v/5|0)-(w/5|0));


const memo=new Map();
function vectors(m,e){const key=[m,e].join();if(memo.has(key))return memo.get(key);
 const s=m-e;if(e<0||e>s||s>25)return [];if(s===1)return [[0,0,0,0]];
 const found=new Map();for(const U of all[s]){const H=U.map(u=>U.map(v=>norm(u,v))),degree=H.map(r=>[0,1,2,3,4].map(h=>r.filter(z=>z===h).length)),W=[0,0,0,0,0],chosen=[];
  for(let i=0;i<s;i++)for(let j=0;j<i;j++)W[H[i][j]]++;
  function go(start,k){if(!k){const out=W.slice(1),id=out.join();if(!found.has(id))found.set(id,out);return;}
   for(let i=start;i<=s-k;i++){for(let h=1;h<5;h++)W[h]+=degree[i][h];for(const j of chosen)W[H[i][j]]++;
    chosen.push(i);go(i+1,k-1);chosen.pop();for(const j of chosen)W[H[i][j]]--;for(let h=1;h<5;h++)W[h]-=degree[i][h];
   }
  }go(0,e);
 }const out=new Map();for(const vec of found.values())for(let f=1;f<5;f++){const z=[1,2,3,4].map(h=>vec[(f*h)%5-1]);out.set(z.join(),z);}const vals=[...out.values()];memo.set(key,vals);return vals;
}
function oneDeep11(a,b,m){const n=a+b+m,L=n+1,cap=[a,b,m].reduce((u,x)=>u+x*(x-1)/2,0)-10*L;const rows=[];
 for(let D=m-25;D<=Math.min(7,cap);D++)for(let x=0;x<=Math.min(a>>1,cap-D);x++)for(let y=0;y<=Math.min(b>>1,cap-D-x);y++){
  const slack=cap-D-x-y,small=new Map();for(const A of vectors(a,x))for(const B of vectors(b,y)){const z=A.map((v,i)=>v+B[i]);small.set(z.join(),z);}
  let check=0,hits=0,first=null;const large=vectors(m,D);
  for(const A of large){if(A.reduce((u,v)=>u+Math.ceil((v-slack)/L),0)>10)continue;
   for(const B of small.values()){check++;const z=A.map((v,i)=>v+B[i]);if(z.every(v=>v%L<=slack)&&z.reduce((u,v)=>u+Math.floor(v/L),0)===10){hits++;first??={A,B,z};}}
  }rows.push({D,x,y,slack,spectra:large.length,small:small.size,checked:check,hits,first});
 }return {a,b,m,cap,rows};
}
const out=[[3,8,28],[4,7,28],[5,6,28]].map(w=>oneDeep11(...w));if(out.some(z=>z.rows.some(r=>r.hits)))throw Error("surviving ten-colour portfolio");console.log(JSON.stringify(out,null,2));
