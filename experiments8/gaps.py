import deeper
from deeper import *
tot=[0]*4
def explore(W,lim):
 if lim<1:return
 tot[0]+=1
 F=''.join(sorted(set(W[0][:7])))
 V=[]
 for w in W:
  R=roots(w,8)
  V.append(sorted(set((g,x,R[i-g]) for i,x in enumerate(R) for g in range(min(lim+1,len(w))) if A(R[i-g],mark(x,F))<=lim-g)))
 V.sort(key=len)
 def searchG(P,r,left):
  if not r:
   if left==lim:return
   tot[3]+=1
   if feas(tuple(P),left,F):print("NEW",W,P,F,lim,left,flush=True);exit()
   return
  for g,x,y in r[0]:
   if g>left:break
   if any(A(y,a)>left-g or A(b,x)>left-g for a,b in P):continue
   tot[1]+=1
   U=P+[(x,y)]
   if any(A(b,c)>left-g for a,b in P for c,d in P if a!=c):continue
   if not set(x)-set(F) and A(y,x)>left-g:continue
   tot[2]+=1
   searchG(U,r[1:],left-g)
 searchG([],V,lim)
deeper.solve=explore
for n in range(2,6):
 deeper.search(n)
 print('Counts',n,tot,flush=True)
