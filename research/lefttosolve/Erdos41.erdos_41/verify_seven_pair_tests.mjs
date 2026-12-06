function b3(row) {
  const seen=new Set();
  for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const s=row[i]+row[j]+row[k];if(seen.has(s))return false;seen.add(s);
  }
  return true;
}
function sums(x,y){const out=new Set();for(const a of x)for(const b of y)out.add(a+b);return out;}
function differences(x,y){const out=new Set();for(const a of x)for(const b of y)out.add(a-b);return out;}
function seven(A) {
  const S=new Set(A),P=sums(S,S),T=sums(S,P),T1=differences(T,S),P2=differences(P,P),
    P1=differences(P,S),S1=differences(S,S);
  return (x,y)=>[T1.has(x+y),P2.has(y-x),P1.has(2*x-y),P.has(3*x-y),
    P1.has(2*y-x),S1.has(2*(y-x)),S.has(3*x-2*y)];
}
let prefixes=0,samples=0,conflicts=0;
const unique=Array(7).fill(0),examples=Array(7).fill(null);
function check(A) {
  prefixes++;
  const start=A.length?A.at(-1)+1:0,legal=[],rules=seven(A);
  for(let x=start;x<=35;x++)if(b3([...A,x]))legal.push(x);
  for(let j=1;j<legal.length;j++)for(let i=0;i<j;i++){
    const x=legal[i],y=legal[j],tests=rules(x,y),bad=!b3([...A,x,y]);
    samples++;
    if(bad!==tests.some(Boolean)) throw Error(JSON.stringify({A,x,y,tests,bad}));
    if(bad)conflicts++;
    if(tests.filter(Boolean).length===1){const k=tests.indexOf(true);unique[k]++;examples[k]??={A:[...A],x,y};}
  }
  for(let x=start;x<=15;x++)if(b3([...A,x]))check([...A,x]);
}
check([]);
const receipt={maximumOldEntry:15,maximumCandidate:35,prefixes,samples,conflicts,unique,examples};
if(examples.some(a=>a===null))throw Error('missing independent witness');
console.log(JSON.stringify(receipt,null,2));
