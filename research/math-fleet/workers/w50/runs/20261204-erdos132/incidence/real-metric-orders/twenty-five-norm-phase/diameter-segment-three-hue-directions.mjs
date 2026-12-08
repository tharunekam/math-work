// Necessary leading and first-difference constraints for marked diameter segments in three-hue banks.
const maxSupport=Number(process.argv[2]||12);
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
function gradeDiameter(U,upper,budgetOnly=false){
 const s=U.length;
 for(const scale of [1,2]){
  const states=V.filter(u=>u&&norm(0,u)===scale&&u<negative(u));if(states.length!==3)throw Error("three unoriented unit vectors expected");
  const table=Array.from({length:s},()=>Array(s));
  for(let i=0;i<s;i++)for(let j=0;j<i;j++){
   const d=F(U[i]%5-U[j]%5,(U[i]/5|0)-(U[j]/5|0)),h=norm(0,d),q=upper[h];
   const M=states.map((u,index)=>states.reduce((b,v,jnd)=>{
    const a=dot(d,u),c=dot(d,v);
    const tags=new Set([mod(a+c),mod(a-c),mod(-a+c),mod(-a-c)]).size;
    let ok=q>=4||q===3&&tags<=3||q===2&&!a&&!c;
    if(ok&&q===3&&index===jnd&&a&&integerSlope(u)!==integerSlope(d))ok=false;
    return b|(ok?1<<jnd:0);
   },0));table[i][j]=table[j][i]=M;
  }
  const all=Array(s).fill(7);
  function assign(dom){
   let change=true;while(change){change=false;for(let i=0;i<s;i++)for(let j=0;j<i;j++){const M=table[i][j];let x=0,y=0;
    for(let a=0;a<3;a++)if(dom[i]&(1<<a)){const v=M[a]&dom[j];if(v){x|=1<<a;y|=v;}}
    if(!x||!y)return false;if(dom[i]!==x||dom[j]!==y){dom[i]=x;dom[j]=y;change=true;}
   }}
   let i=dom.findIndex(z=>bits(z)===2);if(i<0)i=dom.findIndex(z=>bits(z)===3);
   if(i<0)return true;
   for(let b=dom[i];b;b&=b-1){const copy=[...dom];copy[i]=b&-b;if(assign(copy))return true;}
   return false;
  }if(assign(all))return true;
 }return false;
}

const portfolios=[];for(let a=2;a<=4;a++)for(let b=2;b<=4;b++)for(let c=2;c<=4;c++)for(let d=2;d<=4;d++)portfolios.push([0,a,b,c,d]);portfolios.sort((a,b)=>a.reduce((x,y)=>x+y,0)-b.reduce((x,y)=>x+y,0));
for(let s=8;s<=maxSupport;s++){const counts={};for(const U of all[s]){
 const Q=portfolios.find(q=>gradeDiameter(U,q));if(!Q)throw Error("unrestricted portfolio should survive");
 const cost=Q.reduce((a,b)=>a+b,0);counts[cost]=(counts[cost]||0)+1;
 }console.log(JSON.stringify({s,orbits:all[s].length,counts}));}
