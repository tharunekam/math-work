// Necessary leading and first-difference constraints for marked diameter segments in three-hue banks.
const maxSupport=Number(process.argv[2]||6),limit=Number(process.argv[3]||9),isDiameter=process.argv[4]==="diameter";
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

const F=(x,y)=>pack(x,y);
const integerSlope=(z)=>{const x=z%5,y=z/5|0;return x===0?5:mod(y*[0,1,3,2,4][x]);};
const dot=(a,b)=>mod((a%5)*(b%5)+2*(a/5|0)*(b/5|0));
const negative=z=>F(-z%5,-(z/5|0));
const vectors=[1,2].map(h=>V.filter(u=>u&&norm(0,u)===h&&u<negative(u)));
const dz=(u,v)=>pack(u%5-v%5,(u/5|0)-(v/5|0));
const pairs=V.map(d=>vectors.map(z=>z.map((u,i)=>z.map((v,j)=>{const a=dot(d,u),b=dot(d,v);if(!a&&!b)return 2;if(!a||!b)return 3;const t=new Set([a+b,a-b,-a+b,-a-b].map(mod)).size;if(t<=3&&(!isDiameter||i!==j||integerSlope(d)===integerSlope(u)))return 3;return 4;}))));
const portfolios=[];for(let a=1;a<=limit-3;a++)for(let b=1;b<=limit-2-a;b++)for(let c=1;c<limit-a-b;c++)portfolios.push([0,a,b,c,limit-a-b-c]);
function maxSites(U){const m=U.length,S=U.reduce((z,i)=>z|1<<i,0),base=(1<<25)-1-S;let best=-1;
 for(const q of portfolios){const forced=Array(5).fill(false);let fail=false;for(let i=0;i<m;i++)for(let j=0;j<i;j++){const h=norm(U[i],U[j]);if(q[h]===1)fail=true;if(q[h]===2)forced[h]=true;}if(fail)continue;
 const sigs=[[]];for(let h=1;h<=4;h++){const n=sigs.length;if(q[h]===2&&!forced[h])for(let a=0;a<n;a++){sigs.push([...sigs[a],2]);sigs[a].push(1);}else for(const a of sigs)a.push(0);}
 for(let sc=0;sc<2;sc++)for(const sig of sigs){const allowed=U.map(u=>vectors[sc].map(v=>{let z=0;for(const s of V){const d=dz(s,u),h=norm(0,d),p=dot(d,v);if(q[h]===1&&p||q[h]===2&&p&&Math.min(p,5-p)!==sig[h-1])continue;z|=1<<s;}return z;}));
  const indices=[];function choose(i,free){if(m+bits(free)<=best)return;if(i===m){best=m+bits(free);return;}for(let j=0;j<3;j++){let yes=true;for(let k=0;k<i;k++){const d=dz(U[i],U[k]);if(q[norm(0,d)]<pairs[d][sc][j][indices[k]]){yes=false;break;}}if(!yes)continue;indices.push(j);choose(i+1,free&allowed[i][j]);indices.pop();}}
  choose(0,base);
 }}return best;}
const witnessThreshold=process.argv.includes("--examples-at")?Number(process.argv[process.argv.indexOf("--examples-at")+1]):Infinity;
const examples=[];const result=[];for(let m=4;m<=maxSupport;m++){const histogram={};for(const U of all[m]){const x=maxSites(U);if(x>=witnessThreshold)examples.push({m,U,maximum:x});histogram[x]=(histogram[x]||0)+1;}result.push({m,histogram});}console.log(JSON.stringify({limit,isDiameter,result,...(Number.isFinite(witnessThreshold)?{examples}:{})}));