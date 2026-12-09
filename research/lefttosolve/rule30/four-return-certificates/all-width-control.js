'use strict';
// Direct Boolean polynomials and direct physical trajectories use different representations.
function alternate(j) {
  let value=0;
  for(let i=j-1;i>=0;i-=2)value+=2**i;
  return value;
}
function permitted(j,m) {
  for(let k=1;2*k<=j;k++){
    let support=2**(j-2*k);
    for(let i=j-2*k+1;i<j;i+=2)support+=2**i;
    if((support&m)===support)return false;
  }
  return true;
}
function verifyShears(max) {
  const spaces=[],rows=[];
  for(let j=0;j<=max;j++){
    const list=Array.from({length:2**j},(_,m)=>m).filter(m=>permitted(j,m));
    const space=new Set(list),differences=new Set();
    let transitions=0;
    for(const m of list)for(let i=0;i<j;i++)if((m>>>i)&1){
      for(const s of spaces[i]){
        const z=(m^(2**i))|s;
        if(!space.has(z))throw Error('unstable shear at '+[j,m,i,s]);
        differences.add(z);transitions++;
      }
    }
    const remaining=list.filter(m=>!differences.has(m));
    if(remaining.length!==1||remaining[0]!==alternate(j))throw Error('wrong coinvariants '+j);
    spaces.push(list);rows.push({site:j,free_monomials:list.length,elementary_substitutions:transitions,unique_character_monomial:remaining[0]});
  }
  return rows;
}
function directClock(width,word) {
  const mask=2**width-1;
  let chars=0;
  for(let j=0;j<width;j++){
    const a=alternate(j);
    let parity=0,sub=a;
    for(;;){
      let x=sub;
      for(const d of word)x=(x^((x<<1)|(x<<2)|(d===2?3:d)))&mask;
      parity^=(x>>>j)&1;
      if(sub===0)break;sub=(sub-1)&a;
    }
    chars+=parity*2**j;
  }
  return chars;
}
function coefficientClock(width,word) {
  let c=0;const mask=2**width-1;
  for(const d of word)c=(c^(c<<2)^(d!==0?1:0)^(d!==2?2:0)^4)&mask;
  return c;
}
function verifyControls(max) {
  const records=[];
  for(let w=1;w<=max;w++){
    const m=2**Math.ceil(Math.log2(Math.ceil(w/2))),word=Array(m).fill(1);
    const raw=directClock(w,word),basis=Array(w).fill(0);
    let rank=0;
    if(raw!==coefficientClock(w,word))throw Error('baseline disagreement');
    for(let i=0;i<m;i++)for(const d of [0,2]){
      word[i]=d;const actual=directClock(w,word);
      if(actual!==coefficientClock(w,word))throw Error('physical mismatch '+[w,i,d]);
      word[i]=1;let v=actual^raw;
      for(let j=w-1;j>=0;j--)if(v&(2**j)){
        if(basis[j])v^=basis[j];else {basis[j]=v;rank++;break;}
      }
    }
    if(rank!==w)throw Error('rank deficiency');
    records.push({width:w,ticks:m,physical_programs:2*m+1,character_rank:rank});
  }
  return records;
}
function verify(){return{monomial_spaces:verifyShears(12),physical_control_ranks:verifyControls(24)};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verify(),null,2));
