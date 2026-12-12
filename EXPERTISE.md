# Jusqu’où va le contre-exemple à Peng ?

Contre-expertise par agents IA, 12 décembre 2026. Cette note rapporte les objections des agents. Une version antérieure du manuscrit a reçu une relecture humaine informelle, sans rapport d’évaluation par les pairs.

## Verdict proposé

La couronne fournit un contre-exemple à la **lecture littérale** de la [conjecture (19), p. 4](https://arxiv.org/pdf/2612.07848v1#page=4). Tout dépend de deux choix de portée. Les trous noirs statiques sphériques sont inclus dans la classe stationnaire axisymétrique, et la densité demandée sur l’anneau est celle de la source totale des équations d’Einstein. Si l’on exige en plus la condition d’énergie nulle radiale partout à l’extérieur de l’anneau, la couronne est exclue.

La question physique est celle du décalage entre l’horloge locale et l’horloge à l’infini. Un observateur statique de l’anneau mesure exactement une vitesse de la lumière égale à 1.

## Les objections qui peuvent changer la conclusion

**La densité est-elle prise dans le bon référentiel ?** Le [début de l’article de Peng](https://arxiv.org/pdf/2612.07848v1#page=1) relie la densité à la fonction de masse de la famille alors étudiée et à la source totale dans un repère comobile. La [référence de Contreras et al., équations (38) à (40)](https://arxiv.org/pdf/2101.08569#page=4) utilise un repère orthonormé. Pour notre métrique $g=-A\,dt^2+F^{-1}dr^2+r^2d\Omega^2$, la source effective est $T=G/(8\pi)$. Le champ $U=A^{-1/2}\partial_t$ est unitaire et vérifie $G^a{}_b U^b=-(45/r^4)U^a$. Sur l’anneau, $8\pi T(U,U)=1/1125$. Tout autre vecteur unitaire de genre temps mesure également une densité strictement positive. Cette dernière propriété lève l’ambiguïté d’un choix de repère lorsque $p_r=-\rho$. Voir les [contractions vérifiées dans Lean](Peng/Observers.lean).

**Peut-on définir la masse à partir de $A$ ?** Dans la [sous-classe de Peng, p. 2](https://arxiv.org/pdf/2612.07848v1#page=2), $A=F$. Dans la couronne, $A=FH$. En rayon aréal, la masse géométrique de Misner–Sharp est $m=r(1-F)/2$, avec $m'(15)=1/10$. Définir à la place $m_A=r(1-A)/2$ donnerait $m_A'(15)=-3/2$ pour $b=4$, car $r A'=2A$ sur l’orbite. Cette dérivée n’est pas celle qui produit la densité d’Einstein pour la métrique à deux fonctions. Demander explicitement au relecteur si la formule (19) présuppose une restriction supplémentaire de ce type.

**Le temps est-il bien celui de Peng ?** La normalisation $A(\infty)=1$ fixe le temps statique. Dans les [équations (15) à (18), p. 3 et 4](https://arxiv.org/pdf/2612.07848v1#page=3), le terme de rotation est nul et $C=r^2$ sur l’équateur. À $b=4$ et $r=15$, on obtient $A=4/3$, $g(\xi,\xi)=1-A=-1/3$ et $T_{\min}/L_{\rm ph}=1/\sqrt A=\sqrt3/2$. Cela concorde avec le critère géométrique (18). Lean vérifie le [minimum atteint](Peng/Winding.lean) pour les trajectoires équatoriales extérieures effectuant au moins un tour net, et [la géodésique circulaire](Peng/Orbit.lean). La rotation d’un plan orbital quelconque vers l’équateur est un argument de symétrie du texte.

**La matière est-elle admissible ?** Le profil est lisse. Le tenseur effectif se décompose en une partie de Maxwell et un terme anisotrope à densité statique nulle. Le manuscrit justifie la conservation de ce terme par les équations de Maxwell et l’identité de Bianchi contractée. Dans la couronne ouverte $R<r<R+d$, la somme $8\pi(\rho+p_r)=FH'/(rH)$ est strictement négative. Lean y exhibe un vecteur nul $K$ avec $G(K,K)<0$. Aucune dynamique microscopique, stabilité ou formation astrophysique de cette matière n’a été démontrée. La positivité de la densité statique en tout point ne suffit pas à garantir la condition faible pour tous les observateurs.

**Que changerait une hypothèse globale ?** Avec $F,H>0$, $H(\infty)=1$, $m(r_{\rm ph})\ge0$ et $\rho+p_r\ge0$ jusqu’à l’infini, l’identité précédente impose $H'\ge0$. Donc $A(r_{\rm ph})\le1$ et la borne est rétablie dans la classe statique sphérique. Voir la [preuve de la condition suffisante](RelecturePeng.lean) et le rôle de la matière extérieure dans [Walia et al., équation (5)](https://arxiv.org/pdf/2607.11840#page=3). La petite intégrale obtenue sur une traversée radiale donnée ne démontre aucune condition d’énergie moyennée sur des géodésiques complètes.

**Le rayon 9 est-il un horizon d’événements ?** Le modèle global en coordonnées entrantes contient tous les événements de rayon strictement positif. Le [plongement](Peng/Completion.lean) représente la région physique par $x>0$, avec $x=1/r$. Le décalage temporel est nul jusqu’à 10 et redonne le temps retardé à partir de 11. Le [bord conforme](Peng/Conformal.lean) est nul à $x=0$. Une [courbe causale future](Peng/Global.lean) est localement absolument continue et orientée vers le futur presque partout. La frontière du passé du bord est exactement $r=9$ dans ce modèle. Lean contrôle les limites et la frontière dans la topologie produit. Le rayon radial sortant à temps retardé et direction fixes se prolonge transversalement jusqu’au bord dans la carte conforme. La preuve concerne ce bout asymptotique et ne suppose pas de classification des extensions maximales.

## Questions à adresser à un relativiste

1. La densité de la source totale sur l’anneau et le critère (18) suffisent-ils pour tester (19) avec deux fonctions métriques indépendantes ? Une hypothèse physique implicite écarterait-elle ce modèle ?
2. Le rattachement du bord nul à l’infini futur et la définition du passé causal dans cette extension sont-ils suffisants pour l’énoncé visé ?
3. Quelles références donneraient déjà la même localisation des violations d’énergie à masse, charge, aire d’horizon et circonférence photonique fixées ?

Le dossier [Antériorités](ANTERIORITES.md) précise ce qu’on peut déjà déduire de géométries publiées en 2016, avec une correction du signe de la densité disponible en 2021. Aucune priorité n’est revendiquée.
