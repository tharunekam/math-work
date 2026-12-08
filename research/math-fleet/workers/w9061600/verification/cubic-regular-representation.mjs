function audit() {
  const z=[];
  for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)z.push([a,b,c]);
  const regular=([a,b,c])=>[[a,18*c,18*b],[b,a-3*c,18*c-3*b],[c,b,a-3*c]];
  const norm=([a,b,c])=>a**3-6*a*a*c+3*a*b*b-54*a*b*c+9*a*c*c+18*b**3+54*b*c*c+324*c**3;
  const times=([a,b,c],[u,v,w])=>[a*u+18*(b*w+c*v),a*v+b*u-3*(b*w+c*v)+18*c*w,a*w+b*v+c*u-3*c*w];
  const det=([[a,b,c],[d,e,f],[g,h,i]])=>a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);
  let products=0,entries=0;
  for(const x of z)for(const y of z){
    const A=regular(x),B=regular(y),C=regular(times(x,y));
    for(let i=0;i<3;i++)for(let j=0;j<3;j++){
      if(C[i][j]!==A[i][0]*B[0][j]+A[i][1]*B[1][j]+A[i][2]*B[2][j])throw Error('representation law');
      entries++;
    }
    if(det(C)!==norm(times(x,y))||det(A)*det(B)!==det(C))throw Error('determinant law');
    products++;
  }
  return {coordinateBound:2,triples:z.length,pairs:products,checkedMatrixEntries:entries,determinantProducts:products};
}
console.log(JSON.stringify(audit(), null, 2));
