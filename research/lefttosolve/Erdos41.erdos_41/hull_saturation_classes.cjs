'use strict';

function checkHullSaturation(){
  const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
  function choose(n,j){
    if(j<0||j>n)return 0;
    let c=1;for(let i=1;i<=j;i++)c=c*(n-i+1)/i;
    return c;
  }
  function formClasses(h,d,fullSupport=false){
    let classes=0;
    for(let k=1;k<=h;k++){
      function visit(i,p,q,g){
        if(i===d){
          const residues=new Set();
          for(let r=k+q-h;r<=h-p;r++){
            if(gcd(g,Math.abs(r))===1)residues.add((r%k+k)%k);
          }
          classes+=residues.size;return;
        }
        for(let c=-(h-k-q);c<=h-p;c++){
          if(fullSupport&&c===0)continue;
          visit(i+1,p+Math.max(c,0),q+Math.max(-c,0),gcd(g,Math.abs(c)));
        }
      }
      visit(0,0,0,k);
    }
    return classes;
  }
  function bh(row,h){
    const seen=new Set();
    function walk(i,k,sum){
      if(k===0){if(seen.has(sum))return false;seen.add(sum);return true}
      for(let j=i;j<row.length;j++)if(!walk(j,k-1,sum+row[j]))return false;
      return true;
    }
    return walk(0,h,0n);
  }
  const cases=[],binomial=[];
  for(let h=1;h<=6;h++){
    // The highest support size 2h-1 has unit coefficients, so visiting
    // all placements remains finite and elementary.
    const coeffs=[];
    for(let j=0;j<=2*h-1;j++)coeffs.push(formClasses(h,j,true));
    binomial.push({h,constantCorrection:1,coeffs});
    for(let m=2;m<=(h===6?6:7);m++){
      let d=1;for(let i=1;i<=h;i++)d=d*i/gcd(d,i);
      const D=BigInt(d),B=BigInt(8*d*h+3),T=D*B**BigInt(m+2);
      const row=[0n];
      for(let i=1;i<m-1;i++)row.push(T+D*B**BigInt(i-1));
      row.push(2n*T);
      if(!bh(row,h))throw Error('attaining row violates B_h');
      const values=new Set(),classesSeen=new Map();
      let independentExtensions=0;
      const c=new Array(m).fill(0);
      function visit(i,p,q,g,num){
        if(i===m){
          if(p<=q||g!==1)return;
          const k=p-q;
          if(num%BigInt(k)!==0n)throw Error('nonintegral form');
          const x=num/BigInt(k);
          if(x<0n||x>2n*T)return;
          if(values.has(x))throw Error('unplanned affine relation at this value');
          values.add(x);
          const r=c[m-1],res=(r%k+k)%k;
          const tag=[k,res,...c.slice(1,-1)].join(',');
          classesSeen.set(tag,1+(classesSeen.get(tag)||0));
          if(h<=4&&m<=4&&!row.includes(x)){
            if(bh(row.concat([x]),h))throw Error('nonmember admits extension');
            independentExtensions++;
          }
          return;
        }
        for(let a=-(h-1-q);a<=h-p;a++){
          c[i]=a;
          visit(i+1,p+Math.max(0,a),q+Math.max(0,-a),gcd(g,Math.abs(a)),num+BigInt(a)*row[i]);
        }
      }
      visit(0,0,0,0,0n);
      const classes=formClasses(h,m-2);
      const polynomial=1+coeffs.reduce((s,c,j)=>s+c*choose(m-2,j),0);
      if(classesSeen.size!==classes||values.size!==classes+1||values.size!==polynomial)throw Error('class or polynomial mismatch');
      cases.push({h,m,extremalHullCount:values.size,translationClasses:classes,independentExtensions});
    }
  }
  return {status:'PASS',cases,binomial};
}

if(require.main===module) console.log(JSON.stringify(checkHullSaturation(),null,2));
module.exports={checkHullSaturation};
