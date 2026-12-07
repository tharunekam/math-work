'use strict';
function audit(n=32){
  let sidonRows=0,b3Rows=0,badRows=0,badFour=0,diagonalOnly=0;
  function good2(a){
    const S=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++){let d=a[i]+a[j];if(S.has(d))return false;S.add(d);}
    return true;
  }
  function test(a){
    sidonRows++;
    const tris=new Map(),sites=new Set(a),hits=new Map();let b3=true,nonconstant=false;
    for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let d=a[i]+a[j]+a[k],diff=i!==k;if(tris.has(d)){b3=false;if(tris.get(d)&&diff)nonconstant=true;}tris.set(d,(tris.get(d)||false)||diff);}
    for(let i=0;i<a.length;i++)for(let j=0;j<a.length;j++)if(j!==i){let d=a[j]-a[i];for(const z of a){let x=z+d;if(!sites.has(x))hits.set(x,(hits.get(x)||0)+1);}}
    const peak=Math.max(0,...hits.values());
    if((peak<=2)!==b3||(peak>=4)!==nonconstant)throw Error('triple intersection equivalence');
    if(b3)b3Rows++;else{badRows++;if(peak>=4)badFour++;else diagonalOnly++;}
  }
  function next(a,x){test(a);for(let y=x;y<=n;y++){a.push(y);if(good2(a))next(a,y+1);a.pop();}}
  next([0],1);return {command:'node verify_old_gap_triple_intersections.js',diameter:n,sidonRows,b3Rows,
    violations:badRows,violationsWithFourfoldIntersection:badFour,violationsWithPeakExactlyThree:diagonalOnly};
}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(audit(),null,2)+'\n');
