'use strict';

function check(h,n){
  const r=Math.floor(h/2),odd=h%2,fac=x=>{let z=1;for(let i=2;i<=x;i++)z*=i;return z;};
  let rows=0,translatedTests=0,energyTests=0;
  function unique(a){
    const sums=new Set();
    function fill(k,j,s){
      if(k===0){if(sums.has(s))return false;sums.add(s);return true;}
      for(let i=j;i<a.length;i++)if(!fill(k-1,i,s+a[i]))return false;
      return true;
    }
    return fill(h,0,0);
  }
  function audit(a){
    rows++;
    for(let H=0;H<=n;H++){
      const M=Math.max(...a.map(x=>a.filter(y=>x<=y&&y<=x+H).length));
      for(let T=-n-H;T<=n;T++){
        const d=a.map(x=>a.filter(y=>y!==x&&T<=y-x&&y-x<=T+H).length);
        const G=d.reduce((x,y)=>x+y,0),s=d.reduce((x,y)=>x+y**(h-1),0);
        // A symmetric translated range may contain both orientations of one edge.
        const half=Math.ceil(G/2);
        const b=odd?2**(r+1)*fac(r+1)*fac(r)*(r+1)*((r+1)*H+1):2**r*fac(r)**2*(r+1)*(r*H+1);
        const cross=(odd?M:1)*half**r;
        if(cross>b)throw Error('translated signed output');
        const sparse=fac(h)*(h*H+1);
        if(s>Math.max(sparse,2**r*b))throw Error('higher moment');
        if(h===3){
          if(d.reduce((x,y)=>x+y*(y-1),0)>4*H+2||s>5*H+3)throw Error('order-three sharp ledger');
          energyTests++;
        }
        translatedTests++;
      }
    }
  }
  function visit(a,x){audit(a);for(let y=x;y<=n;y++){a.push(y);if(unique(a))visit(a,y+1);a.pop();}}
  visit([0],1);return {order:h,diameter:n,rows,translatedTests,sharpCubicEnergyTests:energyTests};
}
function verify(){return {command:'node verify_translated_rank_patterns.js',tests:[check(2,12),check(3,20),check(4,20),check(5,20)]};}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');
