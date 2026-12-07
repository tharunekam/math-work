'use strict';

function fact(n){let f=1;for(let i=2;i<=n;i++)f*=i;return f;}

function unique(a,h){
  const sums=new Set();
  function visit(left,first,sum){
    if(left===0){if(sums.has(sum))return false;sums.add(sum);return true;}
    for(let i=first;i<a.length;i++)if(!visit(left-1,i,sum+a[i]))return false;
    return true;
  }
  return visit(h,0,0);
}

function audit(h,limit){
  const r=Math.floor(h/2),odd=h%2,coeff=odd?(2*r+1)*4**r*fact(r+1)*fact(r):r*4**r*fact(r)**2;
  let rows=0,crossChecks=0,momentChecks=0;
  function check(a){
    rows++;
    const states=[];
    for(let H=0;H<=limit;H++){
      const deg=a.map((x,i)=>a.slice(i+1).filter(y=>y-x<=H).length);
      const G=deg.reduce((u,v)=>u+v,0),M=1+Math.max(...deg),mom=deg.reduce((u,v)=>u+v**(h-1),0);
      if(mom>coeff*H)throw Error('rank moment');
      states.push({G,M});momentChecks++;
    }
    for(let H=0;H<=limit;H++)for(let L=0;L<=limit;L++){
      const {G}=states[H],{M}=states[L];
      const left=(odd?M:1)*G**r;
      const right=odd?2**(r+1)*fact(r+1)*fact(r)*(L+2*r*H+1-M):2**r*fact(r)**2*(2*r*H);
      if(left>right)throw Error('bipartition allocation');
      crossChecks++;
    }
  }
  function visit(a,x){check(a);for(let t=x;t<=limit;t++){a.push(t);if(unique(a,h))visit(a,t+1);a.pop();}}
  visit([0],1);
  return {order:h,diameter:limit,coefficient:coeff,anchoredRows:rows,crossChecks,momentChecks};
}
function verify(){return {command:'node verify_all_order_gap_allocation.js',tests:[audit(2,20),audit(3,28),audit(4,32),audit(5,32),audit(6,24),audit(7,24)]};}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');
