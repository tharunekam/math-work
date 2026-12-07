/** Exact two-pin Euclidean enumeration. Distinct positive squared labels
are 1 and 3. Coordinates about a directed edge of maximal square m
are (u,sign(r)*sqrt(abs(r)))/(2*sqrt(m)). */
function lowGradeShapes(){
  const palette=[1,3], counts={}, four={}, bigger=[];
  for(const m of palette){
    const D=palette.filter(d=>d<=m), sites=[[0,0],[2*m,0]];
    for(const a of D)for(const b of D){
      const u=a-b+m,r=4*m*a-u*u;
      if(r>=0)sites.push([u,r]);
      if(r>0)sites.push([u,-r]);
    }
    function dist(i,j){
      const [u,r]=sites[i],[v,s]=sites[j], rad=Math.abs(r*s);
      let z=0;while(z*z<rad)z++;if(z*z!==rad)return 0;
      const w=(u-v)**2+Math.abs(r)+Math.abs(s)-2*Math.sign(r*s)*z;
      return D.includes(w/(4*m))?w/(4*m):0;
    }
    function go(P,V){
      counts[P.length]=(counts[P.length]||0)+1;
      if(P.length===4){
        let long=0,longTriangle=false;
        for(let i=0;i<4;i++)for(let j=0;j<i;j++){
          if(dist(P[i],P[j])!==3)continue;long++;
          for(let k=0;k<j;k++)if(dist(P[i],P[k])===3&&dist(P[j],P[k])===3)longTriangle=true;
        }
        const key=long+','+longTriangle;four[key]=(four[key]||0)+1;
      }
      if(P.length>4)bigger.push(P);
      for(let k=0;k<V.length;k++){
        const j=V[k];go(P.concat(j),V.slice(k+1).filter(t=>dist(t,j)>0));
      }
    }
    go([0,1],sites.map((_,i)=>i).slice(2));
  }
  if(bigger.length||Object.keys(four).sort().join(';')!=='1,false;3,true')throw Error(JSON.stringify({bigger,four}));
  return{counts,four,maximum:4};
}

console.log(JSON.stringify(lowGradeShapes(),null,2));
