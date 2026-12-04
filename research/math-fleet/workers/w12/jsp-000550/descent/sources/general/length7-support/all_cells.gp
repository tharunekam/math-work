for(a=1,7,for(b=a+1,60,if(60%(a*b)==0&&gcd(a,b)==1,for(c=-3,3,my(br=vector(7,j,pbranch(a,b,c,j-4)));for(d=-3,3,onecell(a,b,c,d,br))))));
