function check(maxP){
const rows=[];
for(let p=2;p<=maxP;p+=2){
  const classes=[0,0,0,0];let checks=0;
  for(let a=0;a<2**p;a++)for(let b=0;b<2**p;b++){
    const bit=(n,i)=>(n>>>i)&1;
    let u=0,white=0;
    for(let i=0;i<p;i++){u^=bit(a,i)|bit(b,i);white^=1^bit(a,i);}
    let s=0;
    for(let i=0;i<p;i+=2){
      s^=(bit(a,i)|bit(b,i))^(bit(b,i)&u)^(bit(b,i+1)&(u^(1^bit(a,i))));
      u^=bit(a,i)^bit(a,i+1);
    }
    classes[2*white+s]++;
    for(let c0=0;c0<2;c0++)for(let d0=0;d0<2;d0++){
      let c=c0,d=d0;
      for(let i=0;i<2*p;i++){
        const A=bit(a,i%p), B=bit(b,i%p)^Number(i>=p);
        d^=B|c;c^=A|B;
      }
      if((c^c0)!==white||(d^d0)!==s)throw Error(JSON.stringify({p,a,b,c0,d0}));
      checks++;
    }
  }rows.push({p,checks,classes});
}return rows;
}

function classification(maxP) {
 const summary=[];
 for(let p=2;p<=maxP;p+=2){
  const count=1<<p,mask=count-1;let rows=0,evenMixed=0,exceptional=0;
  for(let A=0;A<count;A++){
    const wi=(~A)&mask,parity=n=>{let z=0;for(;n;n&=n-1)z^=1;return z};
    let left=0,l=0,ae=0;
    for(let i=0;i<p;i++){
      const w=(wi>>i)&1;
      l|=((Number(!(i%2))*w)^left^parity(A))<<i;
      if(!(i%2))ae^=(A>>i)&1;
      left^=w;
    }
    const inSpan=l===0||l===mask||l===wi||l===(wi^mask);
    let bias=0;for(let B=0;B<count;B++){
      const s=ae^parity(l&B)^(parity(B)*parity(wi&B));bias+=1-2*s;
      const comp=(~B)&mask,ss=ae^parity(l&comp)^(parity(comp)*parity(wi&comp));
      if((s^ss)!==(parity(wi)*parity(B)))throw Error('complement');
    }
    rows++;
    if(A!==0&&A!==mask){
      if((bias===0)===inSpan||inSpan&&Math.abs(bias)!==count/2)throw Error('quadratic rank');
      if(!parity(wi)){
        evenMixed++;
        let phases=0;for(let i=0;i<p;i++){
          if(((A>>i)&1)!==((A>>((i+1)%p))&1))phases|=1<<(i%2);
        }
        if(inSpan!==(phases!==3))throw Error('cycle');
        if(inSpan)exceptional++;
      }
    }
  }
  summary.push({p,fixed_A_words:rows,mixed_even_white:evenMixed,cyclic_even_run_exception:exceptional});
 }
 return summary;
}

function census(last){
 function orbit(){const x=new Uint32Array(4);x[0]=1; return x;}
 function step(x){for(let i=3;i>0;i--){const z=x[i-1];x[i]=(x[i]^((x[i]<<1)|(x[i]<<2)|(z>>>31)|(z>>>30)))>>>0;}x[0]=(x[0]^((x[0]<<1)|(x[0]<<2)))>>>0;}
 function get(x,i){return (x[i>>>5]>>>(i&31))&1;}
 const x=orbit(),e=[],powers=[];
 for(let t=1,p=1;t<=2**(last+1);t++){step(x);if(t===p){let j=0;while(j<128&&get(x,j)===Number(j===0))j++;if(j===128)throw Error('insufficient width');e.push(j);powers.push(x.slice());p*=2;}}
 const out=[];
 for(let r=1;r<=last;r++){
   const p=2**r,j=e[r],a=orbit();let white=0,sumU=0,sumB=0,evenU=0,linear=0,colorChanges=0,old=get(a,j-1),initA=old;
   for(let t=0;t<p;t++){
    const A=get(a,j-1),B=get(a,j),U=A|B;
    if(t&&A!==old)colorChanges|=1<<((t-1)%2);old=A;
    sumU^=U;sumB^=B;if(t%2===0)evenU^=U;linear^=B&white;white^=1^A;
    step(a);
   }
   if(old!==initA)colorChanges|=1<<((p-1)%2);
   const score=evenU^(sumB&sumU)^linear,row=powers[r+1];
   if(white!==get(row,j+1)||score!==get(row,j+2))throw Error('true orbit mismatch: '+JSON.stringify({r,j,white,score}));
   if((e[r+1]===j+1)!==!!white||(!white&&(e[r+1]===j+2)!==!!score))throw Error('record mismatch');
   out.push({r,first_difference:j,next_first_difference:e[r+1],adjacent_white_parity:white,second_charge:score,parity_classes_with_A_changes:colorChanges});
 }return out;
}
function examples(maxJ,maxP){
 const result=[],mask=(1<<(maxJ+2))-1;
 for(let p=4;p<=maxP;p*=2){const buckets=new Map();
  for(let free=0;free<1<<maxJ;free++){
   let x=(free<<1)|1;const rows=[x];for(let i=0;i<2*p;i++){x=(x^((x<<1)|(x<<2)))&mask;rows.push(x);}
   const diff=rows[0]^rows[p];if(!diff)continue;const j=31-Math.clz32(diff&-diff);if(j<2||j+2>=maxJ+1)continue;
   for(let t=0;t<2;t++){
    const get=(i,k)=>(rows[i%(2*p)]>>>k)&1;let good=true,w1=0,w3=0;
    for(let i=0;i<p;i++){const A=get(t+i,j-1);if(!(i%2)&&!A)good=false;if(i%4===1)w1^=1^A;if(i%4===3)w3^=1^A;}
    if(!good)continue;
    // All columns up to and including D need not return at 2p. For phase one,
    // advance one additional row directly instead of using cyclic indexing.
    let rowEnd=rows[2*p];
    if(t)rowEnd=(rowEnd^((rowEnd<<1)|(rowEnd<<2)))&mask;
    const dc=((rowEnd^rows[t])>>>(j+1))&1,dd=((rowEnd^rows[t])>>>(j+2))&1;
    if(dc!==(w1^w3)||dd!==w1)throw Error('genuine orbit failure');
    const k=[w1,w3].join('');const v=buckets.get(k)||{w1,w3,count:0,first:{physical_seed:'0x'+((free<<1)|1).toString(16),frontier:j,start:t}};v.count++;buckets.set(k,v);
   }
  }
  result.push({p,eligible:[...buckets.values()]});
 }return result;
}
const last=Number(process.argv[2]??27);
if (!Number.isSafeInteger(last)||last<1||last>29)throw Error("orbit exponent must be in [1,29]");
console.log(JSON.stringify({finite:check(8),fixed_predecessor:classification(10),actual_singleton:census(last),four_charge_genuine_examples:examples(18,64)},null,2));
