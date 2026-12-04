\\ Independent breadth-first enumeration of all bad residue cylinders.
\\ norm43_field.gp supplies the common squareclass basis and integral forms.
reviewbit(z,pr,pi43) = {
  my(w = idealval(bn,z,pr));
  if(pr.p==2,return(w%2));
  return(w%2 + 2*(!nfislocalpower(bn,pr,z/pi43^w,2)));
}
reviewplace(pp) = {
  my(P = idealprimedec(bn,pp), pi43 = vector(#P,j,nfbasistoalg(bn,P[j][2])));
  my(cols = vector(#ug,i,sum(j=1,#P,4^(j-1)*reviewbit(ug[i],P[j],pi43[j]))));
  my(todo=List(),accepted=List(),subs,depth=1,stats=List());
  for(r=0,pp-1,listput(todo,[0,r])); listput(todo,[1,0]);
  while(#todo,
    my(newtodo=List(),dead=0,done=0);
    for(r=1,#todo,
      my(ch=todo[r][1],z=todo[r][2],v=if(ch,1,z),w=if(ch,z,1));
      my(a=ab2(v,w),b=ab4(v,w),code=0,unknown=0,fail=0);
      for(j=1,#P,
        my(prec=P[j].e*depth, av=idealval(bn,a,P[j]),bv=idealval(bn,b,P[j]));
        my(mark=-1);
        if(av<prec,mark=reviewbit(a,P[j],pi43[j]));
        if(bv<prec,
          my(bmark=reviewbit(b,P[j],pi43[j]));
          if(mark>=0 && mark!=bmark,fail=1;break); mark=bmark);
        if(mark<0,unknown=1,code+=4^(j-1)*mark));
      if(fail,dead++;next);
      if(!unknown,listput(accepted,code);done++;next);
      for(d=0,pp-1,listput(newtodo,[ch,z+d*pp^depth])));
    listput(stats,[depth,#todo,dead,done,#newtodo]);
    todo=newtodo; depth++;
    if(depth>25,error("unresolved image enumeration")));
  print("IMAGE ",[pp,cols,Set(Vec(accepted)),Vec(stats)]);
}
for(i=1,#qs,reviewplace(qs[i]));
