function sieve(depth) {
  let parents = [];
  const rows = [];
  let good = 0n, bad = 0n, period = 200n, ten = 10n, five = 5n;
  function classify(n, y, top, r, children) {
    const z = 8n*y+1n;
    if (z % five === 0n) { children.push([n,y,top]); return; }
    const unit = (z/(five/5n))%5n;
    if ((r-1)%2===0 && (unit===1n || unit===4n)) good++; else bad++;
  }
  for (let n=0n; n<200n; n++) {
    const m=n*(n+1n)/2n;
    const a=m%10n, b=(m/10n)%10n;
    classify(n,a<b?b-a:a-b,b,1,parents);
  }
  for (let r=1; r<=depth; r++) {
    if (good+bad+BigInt(parents.length)!==period) throw Error('count mismatch');
    rows.push({digits:r,period:String(period),pass:String(good),fail:String(bad),unresolved:parents.length});
    if(r===depth) break;
    const oldPeriod=period;
    period*=10n; five*=5n; good*=10n; bad*=10n;
    const children=[];
    for (const [n,y,previous] of parents) {
      for (let x=n; x<period; x+=oldPeriod) {
        const m=x*(x+1n)/2n;
        const next=(m/(ten*10n))%10n;
        const edge=next>previous?next-previous:previous-next;
        classify(x,y+edge*ten,next,r+1,children);
      }
    }
    ten*=10n; parents=children;
  }
  return rows;
}

function viaDigits(depth) {
  if (!Number.isInteger(depth) || depth<1 || depth>14) throw Error('depth must be 1 to 14');
  function fibers(m,k) {
    let z=8*m+1, v=0;
    while (v<k && z%5===0) { z/=5; v++; }
    if (v===k) return 2*5**Math.floor(k/2);
    if (v%2 || (z%5!==1 && z%5!==4)) return 0;
    return 4*5**(v/2);
  }
  function status(y,k) {
    let z=8*y+1, v=0;
    while(v<k && z%5===0) { z/=5; v++; }
    if(v===k) return 0;
    return v%2===0 && (z%5===1 || z%5===4) ? 1 : -1;
  }
  let frontier=Array.from({length:10},(_,i)=>[i,0,i]);
  let pass=0, fail=0;
  const rows=[];
  for(let k=1;k<=depth;k++){
    const next=[];
    let unresolved=0;
    pass*=10; fail*=10;
    for(const [low,oldY,oldDigit] of frontier){
      for(let digit=0;digit<=9;digit++){
        const m=low+digit*10**k;
        const weight=fibers(m,k+1);
        if (!weight) continue;
        const y=oldY+Math.abs(digit-oldDigit)*10**(k-1);
        const sign=status(y,k);
        if (sign>0) pass+=weight;
        if (sign<0) fail+=weight;
        if (sign===0) {next.push([m,y,digit]); unresolved+=weight;}
      }
    }
    const period=2*10**(k+1);
    if(!Number.isSafeInteger(period) || pass+fail+unresolved!==period) throw Error('bad weight');
    rows.push({digits:k,period:String(period),pass:String(pass),fail:String(fail),unresolved});
    frontier=next;
  }
  return rows;
}

const primary = sieve(14);
const independent = viaDigits(14);
if (JSON.stringify(primary)!==JSON.stringify(independent)) throw Error('independent methods disagree');
console.log(JSON.stringify(primary, null, 2));
