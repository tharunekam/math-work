'use strict';

const twoPower = n => n > 0 && (n & (n-1))===0;
const factorial=n=>{let a=1n;for(let j=2;j<=n;j++)a*=BigInt(j);return a;};
const odd=n=>{while(!(n&1n))n>>=1n;return n;};
const v2=n=>{let k=0;while(!(n&1n)){n>>=1n;k++;}return k;};
const assert=(c,m)=>{if(!c)throw Error(m);};
const dot=(a,b)=>a.reduce((v,e,i)=>v+e*b[i],0);
function moment(d, marks) {
  const E=[1n];
  for(const x of marks){E.push(0n);for(let j=E.length-1;j>0;j--)E[j]+=E[j-1]<<BigInt(x);}
  let z=1n,num=1n;for(let j=1;j<E.length;j++){num*=BigInt(d+j-1);z+=num*E[j];}return z;
}
function orderFactor(d,k){return factorial(d+k-1)/factorial(d-1);}
function firstOddPrime(n){for(let p=3;p<=n;p+=2)if(n%p===0)return p;return 0;}
function valuation(n,p){let v=0;while(n%BigInt(p)===0n){v++;n/=BigInt(p);}return v;}
function replay() {
  let arithmetic=0,saturations=0,faceTests=0,passingChains=0,earlyFailures=0,negativeChoices=0;
  const fs=Array.from({length:303},(_,i)=>factorial(i));
  for(let j=0;j<=300;j++)for(let k=0;k<=300;k++){
    if(k===j+2)continue;
    const d=Math.min(k+1,j+3);if(twoPower(d))continue;
    const p=firstOddPrime(d);assert(p>0,'prime');
    if(k<j+2)assert(valuation(fs[j+2],p)>valuation(fs[k],p),'ordinary endpoint');
    else assert(valuation(fs[k],p)>valuation(fs[j+2],p),'exceptional endpoint');
    arithmetic++;
  }
  // Sample every nonempty/empty matching fixed set through exponent 5.
  for(let mask=0;mask<32;mask++){
    const C=[];for(let i=1;i<=5;i++)if(mask & (1<<(i-1)))C.push(i);
    for(let j=1;j<=10;j++)for(let h=1;h<=10;h++)for(let l=1;l<=14;l++){
      const k=j+2, left=odd(fs[l])*moment(l+1,C),right=odd(fs[h+2])*moment(h+3,C);
      if(left!==right)continue;
      if(C.length)assert(l===h+2,'strict common-base order');
      else assert(l>=h+1,'empty-base terminal plateau');
      let ratioTop=2n*fs[C.length+k+l],ratioBottom=fs[C.length+j+h+2];
      const delta=v2(orderFactor(3,j))+v2(orderFactor(3,h))-v2(fs[k])-v2(fs[l]);
      if(delta>=0)ratioTop<<=BigInt(delta);else ratioBottom<<=BigInt(-delta);
      assert(ratioTop>2n*ratioBottom,'simultaneous signed endpoints');saturations++;
    }
  }
  // Two positive multisets of lattice generators have the same zonotope:
  // on each selected oriented line put b copies of a*v against a copies of b*v.
  // This samples the conditional counting argument only, not actual moment identities.
  let seed=1453729;const rnd=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n;};
  function test(r,mode) {
    const ordinary=[],exceptional=[];
    function add(v,a,b) {
      for(let i=0;i<a;i++)ordinary.push(v.map(x=>b*x));
      for(let i=0;i<b;i++)exceptional.push(v.map(x=>a*x));
    }
    for(let i=0;i<r;i++){
      const unit=Array(r).fill(0);unit[i]=mode===0?1:(rnd(2)?1:-1);
      if(mode===0){const k=i===0?3:2**(i+1);add(unit,k,k);}
      else {
        add(unit,1+rnd(7),1+rnd(6));
        if(rnd(2))add(unit.map(x=>-x),1+rnd(5),1+rnd(4));
      }
    }
    if(mode===1)for(let i=0;i<r;i++){
      const v=Array.from({length:r},()=>rnd(5)-2);
      if(v.some(x=>x!==0))add(v,1+rnd(5),1+rnd(6));
    }
    let w=Array(r).fill(0),last=1;
    for(let j=0;j<r;j++){
      const counts=xs=>xs.filter(v=>dot(w,v)>0).length;
      const a=counts(ordinary)+1,b=counts(exceptional)+3;
      if(a===b||!twoPower(Math.min(a,b))){earlyFailures++;return;}
      const selected=a<b?ordinary:exceptional,sign=selected.some(v=>v[j]>0&&v.every((e,h)=>h===j||e===0))?1:-1;
      // Magnify the old functional to preserve all previously strict signs.
      if(sign<0)negativeChoices++;
      const previous=w;w=w.map(x=>x*1024);w[j]+=sign;
      for(const v of ordinary.concat(exceptional)){
        const before=dot(previous,v);
        assert(!before||Math.sign(dot(w,v))===Math.sign(before),'lex face');
      }
      const now=Math.min(counts(ordinary)+1,counts(exceptional)+3);
      assert(now>last,'strictly increasing minimum');faceTests++;
      if(!twoPower(now)||counts(ordinary)+1===counts(exceptional)+3){earlyFailures++;return;}
      assert(now>=2*last,'doubling');last=now;
    }
    assert(ordinary.length+1>=2**r && exceptional.length+3>=2**r,'rank bound');
    if(mode===0)assert(last===2**(r+1),'strong initial step');
    passingChains++;
  }
  for(let r=1;r<=5;r++){test(r,0);for(let j=0;j<250;j++)test(r,1);}
  return {status:'passed',non_dyadic_endpoint_pairs:arithmetic,
    saturated_mixed_endpoint_arithmetic_checks:saturations,
    equal_zonotope_test_models:1255,lexicographic_transitions:faceTests,negative_lexicographic_choices:negativeChoices,
    successful_chain_checks:passingChains,necessary_conditions_violated:earlyFailures};
}
if(typeof module!=='undefined')module.exports={replay};
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(replay(),null,2));
