export function cornerPacking(width,height,bx,by,ks,options={}){
 if(ks.length>30||ks.some(k=>!Number.isInteger(k)||k<1)||new Set(ks).size!==ks.length||bx<0||by<0||bx>width||by>height)throw Error('Invalid corner inventory');
 const area=ks.reduce((s,k)=>s+k*(k+1),bx*by);if(area!==width*height)throw Error('Area mismatch');
 ks=ks.slice().sort((a,b)=>b-a);const n=ks.length,mid=n>>1,lowMask=(1<<mid)-1,full=2**n-1,limit=Math.max(width,height);
 const weight=ks.map(k=>Math.ceil(k/2)),allWeight=weight.reduce((a,b)=>a+b,0);
 const make=(values,reverse,amount,signedWidth)=>{const base=reverse?1n<<BigInt(amount):1n,tab=Array(1<<values.length);tab[0]=base;const mask=(2n<<BigInt(amount))-1n;
  for(let m=1;m<tab.length;m++){const bit=m&-m,i=31-Math.clz32(bit),v=tab[m^bit],a=BigInt(values[i]);tab[m]=reverse?v|(v>>a)|(signedWidth?v>>(a+1n):0n):(v|(v<<a)|(signedWidth?v<<(a+1n):0n))&mask;}return tab;};
 const L=make(ks.slice(0,mid),false,limit,true),R=make(ks.slice(mid),true,limit,true),CL=make(weight.slice(0,mid),false,allWeight,false),CR=make(weight.slice(mid),true,allWeight,false);
 const sums=values=>{const z=new Int16Array(1<<values.length);for(let m=1;m<z.length;m++){const b=m&-m;z[m]=z[m^b]+values[31-Math.clz32(b)];}return z;};
 const W1=sums(weight.slice(0,mid)),W2=sums(weight.slice(mid));
 const shifted=Array.from({length:limit+1},(_,i)=>BigInt(limit-i)),shiftC=Array.from({length:allWeight+1},(_,i)=>BigInt(allWeight-i));
 const can=(m,x)=>!!(L[m&lowMask]&(R[m>>>mid]>>shifted[x]));
 function charges(m,cx,cy){const x=(width%2?height:0)-cx,y=(height%2?width:0)-cy,T=W1[m&lowMask]+W2[m>>>mid];for(const v of [x+y,x-y]){const q=(T+v/2)/2;if(!Number.isInteger(q)||q<0||q>T||!(CL[m&lowMask]&(CR[m>>>mid]>>shiftC[q])))return false;}return true;}
 const init=[];if(bx>0)init.push(bx,by);if(bx<width)init.push(width,0);
 const dead=new Set(),trail=[],counts={nodes:0,memo:0,charge:0,vertical:0,horizontal:0,forced:0},budget=options.budget??5000000;let witness=null,limited=false;
 function go(row,rem,cx,cy){
  if(++counts.nodes>budget){limited=true;return false;}if(!rem){if(row.some((v,j)=>j%2&&v!==height))throw Error('Area/skyline inconsistency');witness=trail.slice();return true;}
  const key=rem+':'+String.fromCharCode(...row);if(dead.has(key)){counts.memo++;return false;}
  if(!charges(rem,cx,cy)){counts.charge++;return false;}
  let bestHeight=height,place=-1;const levels=new Set();
  for(let j=1;j<row.length;j+=2){const h=row[j];if(h<height&&!can(rem,height-h)){counts.vertical++;return false;}if(h<bestHeight){bestHeight=h;place=j-1;}if(h<height)levels.add(h);}
  if(place<0)return false;
  for(const y of levels){let left=0,opening=0;for(let j=0;j<row.length;j+=2){if(row[j+1]<=y)opening+=row[j]-left;else if(opening){if(!can(rem,opening)){counts.horizontal++;return false;}opening=0;}left=row[j];}if(opening&&!can(rem,opening)){counts.horizontal++;return false;}}
  const x=place?row[place-2]:0,y=bestHeight,gap=row[place]-x;
  for(let r=rem;r;r&=r-1){const bit=r&-r,i=31-Math.clz32(bit),k=ks[i];
   for(const w of [k,k+1]){const h=2*k+1-w;if(w>gap||y+h>height)continue;if(!trail.length&&options.first&&(k!==options.first[0]||w!==options.first[1]))continue;
    if(!can(rem^bit,gap-w)){counts.forced++;continue;}
    const next=[];function add(end,h){if(next.length&&next.at(-1)===h)next[next.length-2]=end;else next.push(end,h);}
    for(let j=0;j<row.length;j+=2){if(j!==place)add(row[j],row[j+1]);else{add(x+w,y+h);if(x+w<row[j])add(row[j],y);}}
    trail.push([k,x,y,w,h]);
    if(go(next,rem^bit,cx+(w%2?(x%2?-h:h):0),cy+(h%2?(y%2?-w:w):0)))return true;
    trail.pop();if(limited)return false;
   }
  }if(dead.size<300000)dead.add(key);return false;
 }
 const found=go(init,full,bx%2?by:0,by%2?bx:0);return {width,height,bx,by,labels:ks,first:options.first??null,budget,counts,status:found?'witness':limited?'partial':'excluded',witness};
}
